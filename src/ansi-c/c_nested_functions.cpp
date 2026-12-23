/*******************************************************************\

Module: C Language Type Checking

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Static chains for GCC nested functions

#include "c_nested_functions.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/cprover_prefix.h>
#include <util/exception_utils.h>
#include <util/expr_iterator.h>
#include <util/find_symbols.h>
#include <util/pointer_expr.h>
#include <util/prefix.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/symbol_table_base.h>

#include <algorithm>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace
{
/// Orders identifiers by their string, which, unlike the order of irep_idt,
/// does not depend on the order in which strings were first used.
struct id_string_lesst
{
  bool operator()(const irep_idt &a, const irep_idt &b) const
  {
    return id2string(a) < id2string(b);
  }
};

using identifier_sett = std::set<irep_idt, id_string_lesst>;

/// Symbols that implement the static chain of one nested function.
struct static_chaint
{
  /// The parameter holding the activation number.
  symbol_exprt parameter;
  /// The local variable of the function the nested function is defined in
  /// that holds the number of the current activation.
  symbol_exprt activation;
  /// The counter of activations.
  symbol_exprt counter;
  /// For each variable of an enclosing function that the nested function
  /// uses, the table from activation numbers to the address of the variable.
  std::map<irep_idt, symbol_exprt, id_string_lesst> tables;
};

class nested_function_loweringt
{
public:
  nested_function_loweringt(
    symbol_table_baset &symbol_table,
    const irep_idt &outermost_function,
    codet &outermost_body,
    const std::vector<std::pair<irep_idt, irep_idt>> &nested_functions)
    : symbol_table(symbol_table),
      outermost_function(outermost_function),
      outermost_body(outermost_body)
  {
    functions.push_back(outermost_function);
    for(const auto &entry : nested_functions)
    {
      functions.push_back(entry.first);
      parent.emplace(entry.first, entry.second);
      children[entry.second].push_back(entry.first);
    }
  }

  void operator()();

private:
  symbol_table_baset &symbol_table;
  const irep_idt outermost_function;
  codet &outermost_body;

  /// The outermost function, followed by the nested functions.
  std::vector<irep_idt> functions;
  std::unordered_map<irep_idt, irep_idt> parent;
  std::unordered_map<irep_idt, std::vector<irep_idt>> children;

  /// Local variables of enclosing functions used by each function.
  std::unordered_map<irep_idt, identifier_sett> used_variables;
  /// Nested functions that each function calls or takes the address of.
  std::unordered_map<irep_idt, identifier_sett> referenced_functions;
  /// The variables of enclosing functions that each nested function needs,
  /// including the activation numbers needed to call nested functions and
  /// the variables needed by the nested functions defined in it.
  std::unordered_map<irep_idt, identifier_sett> captured;
  std::unordered_map<irep_idt, static_chaint> static_chains;

  codet &body(const irep_idt &function);
  irep_idt owner(const irep_idt &identifier) const;
  bool is_strict_ancestor(const irep_idt &ancestor, irep_idt function) const;
  bool is_variable(const irep_idt &identifier) const;
  bool needs_static_chain(const irep_idt &function) const
  {
    return static_chains.find(function) != static_chains.end();
  }

  void collect_uses(const irep_idt &function);
  void compute_captured();
  irep_idt activation_name(const irep_idt &nested, const irep_idt &in) const;
  symbol_exprt activation_expr(const irep_idt &nested, const irep_idt &in);
  void add_symbols(const irep_idt &nested);
  void add_tables(const irep_idt &nested);
  symbol_exprt add_symbol(symbolt symbol);

  void add_activation_numbers(const irep_idt &function);
  void replace_markers(
    exprt &expr,
    const irep_idt &function,
    std::vector<std::unordered_set<irep_idt>> &scopes);
  code_blockt record_addresses(
    const irep_idt &nested,
    const irep_idt &function,
    bool is_definition,
    const std::vector<std::unordered_set<irep_idt>> &scopes,
    const source_locationt &source_location);
  void rewrite_references(exprt &expr, const irep_idt &function);
  void rewrite_captured(exprt &expr, const static_chaint &chain);
  void check_types(const irep_idt &function);
};

codet &nested_function_loweringt::body(const irep_idt &function)
{
  if(function == outermost_function)
    return outermost_body;
  else
    return to_code(symbol_table.get_writeable_ref(function).value);
}

/// The function that \p identifier is local to: all local symbols of a
/// function have its name followed by `::` as prefix, and those of a nested
/// function have the longest such prefix.
irep_idt nested_function_loweringt::owner(const irep_idt &identifier) const
{
  irep_idt result;
  std::size_t result_length = 0;
  for(const auto &function : functions)
  {
    const std::string prefix = id2string(function) + "::";
    if(
      prefix.size() > result_length &&
      has_prefix(id2string(identifier), prefix))
    {
      result = function;
      result_length = prefix.size();
    }
  }
  return result;
}

bool nested_function_loweringt::is_strict_ancestor(
  const irep_idt &ancestor,
  irep_idt function) const
{
  for(auto it = parent.find(function); it != parent.end();
      it = parent.find(function))
  {
    function = it->second;
    if(function == ancestor)
      return true;
  }
  return false;
}

bool nested_function_loweringt::is_variable(const irep_idt &identifier) const
{
  const symbolt *symbol = symbol_table.lookup(identifier);
  return symbol != nullptr && !symbol->is_static_lifetime && !symbol->is_type &&
         !symbol->is_macro && symbol->type.id() != ID_code;
}

void nested_function_loweringt::collect_uses(const irep_idt &function)
{
  const codet &code = body(function);
  for(auto it = code.depth_cbegin(); it != code.depth_cend(); ++it)
  {
    if(it->id() != ID_symbol)
      continue;

    const irep_idt &identifier = to_symbol_expr(*it).get_identifier();
    if(parent.find(identifier) != parent.end())
      referenced_functions[function].insert(identifier);
    else if(is_variable(identifier))
    {
      const irep_idt variable_owner = owner(identifier);
      if(
        !variable_owner.empty() && is_strict_ancestor(variable_owner, function))
      {
        used_variables[function].insert(identifier);
      }
    }
  }
}

/// The variable that holds the activation number to call \p nested with, or to
/// take its address, in \p in. In \p nested itself and in the functions nested
/// in it this is the static chain of \p nested, and elsewhere the number of
/// the current activation of the function \p nested is defined in.
irep_idt nested_function_loweringt::activation_name(
  const irep_idt &nested,
  const irep_idt &in) const
{
  if(nested == in || is_strict_ancestor(nested, in))
    return id2string(nested) + "::" CPROVER_PREFIX "static_chain";
  else
    return id2string(nested) + "$activation";
}

symbol_exprt nested_function_loweringt::activation_expr(
  const irep_idt &nested,
  const irep_idt &in)
{
  const static_chaint &chain = static_chains.at(nested);
  if(nested == in || is_strict_ancestor(nested, in))
    return chain.parameter;
  else
    return chain.activation;
}

void nested_function_loweringt::compute_captured()
{
  // a fixed point, as whether a nested function needs a static chain depends
  // on the nested functions it calls, which may in turn call it
  std::unordered_set<irep_idt> needs_chain;
  bool changed = true;
  while(changed)
  {
    changed = false;
    for(const auto &function : functions)
    {
      if(function == outermost_function)
        continue;

      identifier_sett result = used_variables[function];

      for(const auto &nested : referenced_functions[function])
      {
        if(needs_chain.find(nested) == needs_chain.end())
          continue;
        const irep_idt activation = activation_name(nested, function);
        if(owner(activation) != function)
          result.insert(activation);
      }

      for(const auto &child : children[function])
      {
        for(const auto &variable : captured[child])
        {
          if(owner(variable) != function)
            result.insert(variable);
        }
      }

      if(result != captured[function])
      {
        captured[function] = std::move(result);
        needs_chain.insert(function);
        changed = true;
      }
    }
  }
}

symbol_exprt nested_function_loweringt::add_symbol(symbolt symbol)
{
  const symbol_exprt result = symbol.symbol_expr();
  if(symbol_table.add(symbol))
  {
    throw invalid_source_file_exceptiont{
      "failed to add symbol '" + id2string(symbol.name) +
        "' for the static chain of a nested function",
      symbol.location};
  }
  return result;
}

void nested_function_loweringt::add_symbols(const irep_idt &nested)
{
  symbolt &function_symbol = symbol_table.get_writeable_ref(nested);
  const source_locationt location = function_symbol.location;
  const irep_idt mode = function_symbol.mode;
  const irep_idt module = function_symbol.module;

  static_chaint chain{
    symbol_exprt{activation_name(nested, nested), size_type()},
    symbol_exprt{id2string(nested) + "$activation", size_type()},
    symbol_exprt{
      CPROVER_PREFIX "static_chain_counter::" + id2string(nested), size_type()},
    {}};

  // the parameter
  parameter_symbolt parameter;
  parameter.name = chain.parameter.get_identifier();
  parameter.base_name = CPROVER_PREFIX "static_chain";
  parameter.type = size_type();
  parameter.location = location;
  parameter.mode = mode;
  parameter.module = module;
  add_symbol(parameter);

  code_typet &code_type = to_code_type(function_symbol.type);
  code_typet::parametert code_parameter{size_type()};
  code_parameter.set_identifier(parameter.name);
  code_parameter.set_base_name(parameter.base_name);
  code_parameter.set(ID_C_static_chain, true);
  code_parameter.add_source_location() = location;
  code_type.parameters().insert(code_type.parameters().begin(), code_parameter);
  function_symbol.value.type() = code_type;

  // the activation number, a local variable of the enclosing function
  symbolt activation{chain.activation.get_identifier(), size_type(), mode};
  activation.base_name = id2string(function_symbol.base_name) + "$activation";
  activation.location = location;
  activation.module = module;
  activation.is_lvalue = true;
  activation.is_thread_local = true;
  activation.is_file_local = true;
  add_symbol(activation);

  // the counter of activations
  symbolt counter{chain.counter.get_identifier(), size_type(), mode};
  counter.base_name = counter.name;
  counter.location = location;
  counter.module = module;
  counter.value = from_integer(0, size_type());
  counter.is_lvalue = true;
  counter.is_static_lifetime = true;
  counter.is_file_local = true;
  add_symbol(counter);

  static_chains.emplace(nested, std::move(chain));
}

/// Add the tables of addresses of the variables that \p nested captures; all
/// activation numbers and static chains must already exist.
void nested_function_loweringt::add_tables(const irep_idt &nested)
{
  const symbolt &function_symbol = symbol_table.lookup_ref(nested);
  const source_locationt location = function_symbol.location;
  const irep_idt mode = function_symbol.mode;
  const irep_idt module = function_symbol.module;
  static_chaint &chain = static_chains.at(nested);

  for(const auto &variable : captured.at(nested))
  {
    const symbolt &variable_symbol = symbol_table.lookup_ref(variable);
    const array_typet table_type{
      pointer_type(variable_symbol.type), infinity_exprt{size_type()}};

    const std::string prefix =
      CPROVER_PREFIX "static_chain::" + id2string(nested) + "::";
    std::string name = prefix + id2string(variable_symbol.base_name);
    for(std::size_t i = 1; symbol_table.has_symbol(name); ++i)
    {
      name =
        prefix + id2string(variable_symbol.base_name) + "$" + std::to_string(i);
    }

    symbolt table{name, table_type, mode};
    table.base_name = name.substr(prefix.size());
    table.location = location;
    table.module = module;
    table.value = array_of_exprt{
      null_pointer_exprt{pointer_type(variable_symbol.type)}, table_type};
    table.is_lvalue = true;
    table.is_static_lifetime = true;
    table.is_file_local = true;
    chain.tables.emplace(variable, add_symbol(table));
  }
}

/// On entry to \p function, take a fresh activation number for each nested
/// function defined in it that needs a static chain.
void nested_function_loweringt::add_activation_numbers(const irep_idt &function)
{
  code_blockt entry;
  for(const auto &nested : children[function])
  {
    if(!needs_static_chain(nested))
      continue;

    const static_chaint &chain = static_chains.at(nested);
    const source_locationt &location = symbol_table.lookup_ref(nested).location;

    code_frontend_declt decl{chain.activation};
    decl.add_source_location() = location;
    entry.add(decl);

    codet atomic_begin{ID_atomic_begin};
    atomic_begin.add_source_location() = location;
    entry.add(atomic_begin);

    code_frontend_assignt increment{
      chain.counter,
      plus_exprt{chain.counter, from_integer(1, chain.counter.type())}};
    increment.add_source_location() = location;
    entry.add(increment);

    code_frontend_assignt assign{chain.activation, chain.counter};
    assign.add_source_location() = location;
    entry.add(assign);

    codet atomic_end{ID_atomic_end};
    atomic_end.add_source_location() = location;
    entry.add(atomic_end);
  }

  if(entry.statements().empty())
    return;

  code_blockt &function_body = to_code_block(body(function));
  function_body.statements().insert(
    function_body.statements().begin(),
    entry.statements().begin(),
    entry.statements().end());
}

/// Code that records, for the current activation of \p function, the
/// addresses of the variables that \p nested uses. At a forward declaration,
/// only the variables of \p function that are in scope are recorded.
code_blockt nested_function_loweringt::record_addresses(
  const irep_idt &nested,
  const irep_idt &function,
  bool is_definition,
  const std::vector<std::unordered_set<irep_idt>> &scopes,
  const source_locationt &source_location)
{
  const static_chaint &chain = static_chains.at(nested);

  code_blockt result;
  for(const auto &entry : chain.tables)
  {
    const irep_idt &variable = entry.first;
    const symbolt &variable_symbol = symbol_table.lookup_ref(variable);

    // Variables of enclosing functions of `function`, and the parameters of
    // `function`, are always available. (The activation numbers are declared
    // at the start of the body of `function`.)
    if(
      !is_definition && owner(variable) == function &&
      !variable_symbol.is_parameter &&
      std::none_of(
        scopes.begin(),
        scopes.end(),
        [&variable](const std::unordered_set<irep_idt> &scope)
        { return scope.find(variable) != scope.end(); }))
    {
      continue;
    }

    // assign the whole table, as contract instrumentation does not check
    // assignments to (whole) symbols with CPROVER prefix
    code_frontend_assignt assign{
      entry.second,
      with_exprt{
        entry.second,
        chain.activation,
        address_of_exprt{variable_symbol.symbol_expr()}}};
    assign.add_source_location() = source_location;
    result.add(assign);
  }
  result.add_source_location() = source_location;
  return result;
}

void nested_function_loweringt::replace_markers(
  exprt &expr,
  const irep_idt &function,
  std::vector<std::unordered_set<irep_idt>> &scopes)
{
  if(expr.id() == ID_code)
  {
    codet &code = to_code(expr);
    const irep_idt &statement = code.get_statement();

    if(statement == ID_skip && !code.get(ID_C_nested_function).empty())
    {
      const irep_idt nested = code.get(ID_C_nested_function);
      const source_locationt source_location = code.source_location();
      if(needs_static_chain(nested) && parent.at(nested) == function)
      {
        code = record_addresses(
          nested,
          function,
          code.get_bool(ID_C_nested_function_definition),
          scopes,
          source_location);
      }
      else
      {
        code = code_skipt{};
        code.add_source_location() = source_location;
      }
      return;
    }

    if(statement == ID_decl)
      scopes.back().insert(to_code_frontend_decl(code).get_identifier());

    if(statement == ID_block || statement == ID_for)
    {
      scopes.emplace_back();
      for(auto &op : code.operands())
        replace_markers(op, function, scopes);
      scopes.pop_back();
      return;
    }
  }

  for(auto &op : expr.operands())
    replace_markers(op, function, scopes);
}

/// Pass the activation number in calls of nested functions that need a static
/// chain, and make their addresses specific to the activation.
void nested_function_loweringt::rewrite_references(
  exprt &expr,
  const irep_idt &function)
{
  if(
    expr.id() == ID_side_effect &&
    to_side_effect_expr(expr).get_statement() == ID_function_call &&
    to_side_effect_expr_function_call(expr).function().id() == ID_symbol)
  {
    side_effect_expr_function_callt &call =
      to_side_effect_expr_function_call(expr);
    const irep_idt &callee = to_symbol_expr(call.function()).get_identifier();
    if(needs_static_chain(callee))
    {
      call.function().type() = symbol_table.lookup_ref(callee).type;
      call.arguments().insert(
        call.arguments().begin(), activation_expr(callee, function));
      for(auto &argument : call.arguments())
        rewrite_references(argument, function);
      return;
    }
  }
  else if(
    expr.id() == ID_address_of &&
    to_address_of_expr(expr).object().id() == ID_symbol &&
    needs_static_chain(
      to_symbol_expr(to_address_of_expr(expr).object()).get_identifier()))
  {
    const irep_idt &nested =
      to_symbol_expr(to_address_of_expr(expr).object()).get_identifier();
    const source_locationt source_location = expr.source_location();
    const typet pointer = expr.type();
    const symbol_exprt function_expr =
      symbol_table.lookup_ref(nested).symbol_expr();
    plus_exprt address_with_offset{
      typecast_exprt{
        address_of_exprt{function_expr}, pointer_type(char_type())},
      activation_expr(nested, function)};
    // not subject to checks of pointer arithmetic
    address_with_offset.set(ID_C_static_chain, true);
    expr = typecast_exprt{std::move(address_with_offset), pointer};
    expr.add_source_location() = source_location;
    return;
  }
  else if(
    expr.id() == ID_symbol &&
    needs_static_chain(to_symbol_expr(expr).get_identifier()))
  {
    // any other use, which needs the updated type
    expr.type() =
      symbol_table.lookup_ref(to_symbol_expr(expr).get_identifier()).type;
  }

  for(auto &op : expr.operands())
    rewrite_references(op, function);
}

/// Access the variables of enclosing functions that the nested function uses
/// via its static chain \p chain.
void nested_function_loweringt::rewrite_captured(
  exprt &expr,
  const static_chaint &chain)
{
  if(
    expr.id() == ID_address_of &&
    to_address_of_expr(expr).object().id() == ID_symbol)
  {
    const auto table_it = chain.tables.find(
      to_symbol_expr(to_address_of_expr(expr).object()).get_identifier());
    if(table_it != chain.tables.end())
    {
      const source_locationt source_location = expr.source_location();
      expr = index_exprt{table_it->second, chain.parameter};
      expr.add_source_location() = source_location;
      return;
    }
  }
  else if(expr.id() == ID_symbol)
  {
    const auto table_it =
      chain.tables.find(to_symbol_expr(expr).get_identifier());
    if(table_it != chain.tables.end())
    {
      const source_locationt source_location = expr.source_location();
      const bool is_lvalue = expr.get_bool(ID_C_lvalue);
      expr = dereference_exprt{index_exprt{table_it->second, chain.parameter}};
      expr.add_source_location() = source_location;
      if(is_lvalue)
        expr.set(ID_C_lvalue, true);
      return;
    }
  }

  for(auto &op : expr.operands())
    rewrite_captured(op, chain);
}

/// Collect the symbols in the sizes of array types in \p type.
static void
find_symbols_in_type(const typet &type, std::set<symbol_exprt> &symbols)
{
  if(type.id() == ID_array)
    find_symbols(to_array_type(type).size(), symbols);

  if(type.has_subtype())
    find_symbols_in_type(to_type_with_subtype(type).subtype(), symbols);
  else if(type.id() == ID_code)
  {
    const code_typet &code_type = to_code_type(type);
    find_symbols_in_type(code_type.return_type(), symbols);
    for(const auto &parameter : code_type.parameters())
      find_symbols_in_type(parameter.type(), symbols);
  }
  else if(type.id() == ID_struct || type.id() == ID_union)
  {
    for(const auto &component : to_struct_union_type(type).components())
      find_symbols_in_type(component.type(), symbols);
  }
}

/// Reject uses of variables of enclosing functions in types, such as the size
/// of a variable-length array, which the static chain does not cover.
void nested_function_loweringt::check_types(const irep_idt &function)
{
  const symbolt &function_symbol = symbol_table.lookup_ref(function);

  auto check = [this, &function, &function_symbol](
                 const typet &type, const source_locationt &location)
  {
    std::set<symbol_exprt> symbols;
    find_symbols_in_type(type, symbols);
    for(const auto &symbol : symbols)
    {
      const irep_idt &identifier = symbol.get_identifier();
      const irep_idt symbol_owner = owner(identifier);
      if(
        is_variable(identifier) && !symbol_owner.empty() &&
        is_strict_ancestor(symbol_owner, function))
      {
        // the size of a variable-length array `a` is `a$array_size`
        std::string name =
          id2string(symbol_table.lookup_ref(identifier).base_name);
        name = name.substr(0, name.find("$array_size"));
        throw invalid_source_file_exceptiont{
          "nested function '" + id2string(function_symbol.base_name) +
            "' uses a type that depends on '" + name +
            "' of an enclosing function (such as a variable-length array "
            "type), which is not supported",
          location};
      }
    }
  };

  check(function_symbol.type, function_symbol.location);

  const codet &code = body(function);
  for(auto it = code.depth_cbegin(); it != code.depth_cend(); ++it)
  {
    const source_locationt &location = it->source_location().is_nil()
                                         ? function_symbol.location
                                         : it->source_location();
    check(it->type(), location);
  }
}

void nested_function_loweringt::operator()()
{
  for(const auto &function : functions)
    collect_uses(function);

  compute_captured();

  for(const auto &function : functions)
  {
    if(function != outermost_function && !captured[function].empty())
      add_symbols(function);
  }

  for(const auto &function : functions)
  {
    if(needs_static_chain(function))
      add_tables(function);
  }

  if(static_chains.empty())
  {
    // nothing to do but removing the markers
    for(const auto &function : functions)
    {
      std::vector<std::unordered_set<irep_idt>> scopes{1};
      replace_markers(body(function), function, scopes);
    }
    return;
  }

  for(const auto &function : functions)
  {
    add_activation_numbers(function);

    std::vector<std::unordered_set<irep_idt>> scopes{1};
    replace_markers(body(function), function, scopes);

    rewrite_references(body(function), function);

    if(needs_static_chain(function))
      rewrite_captured(body(function), static_chains.at(function));

    if(function != outermost_function)
      check_types(function);
  }
}
} // namespace

void lower_nested_functions(
  symbol_table_baset &symbol_table,
  const irep_idt &outermost_function,
  codet &outermost_body,
  const std::vector<std::pair<irep_idt, irep_idt>> &nested_functions)
{
  nested_function_loweringt{
    symbol_table, outermost_function, outermost_body, nested_functions}();
}
