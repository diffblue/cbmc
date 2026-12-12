/*******************************************************************\

Module: Check for Uses of Uninitialized Local Variables

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Check for Uses of Uninitialized Local Variables

#include "uninitialized_check.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/cprover_prefix.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table_base.h>

#include <goto-programs/goto_model.h>

#include <ansi-c/expr2c.h>

#include "c_library.h"

#include <functional>
#include <map>
#include <memory>

/// Arrays of scalars up to this size are tracked element by element
static const std::size_t max_elementwise_array_size = 64;

/// The shadow of a variable or of a part of it
struct shadow_nodet
{
  /// Leaves have a shadow variable, other nodes are structs
  std::optional<symbol_exprt> shadow;

  /// The shadow variable is an array of Booleans, one per element
  bool elementwise = false;

  /// The shadows of the members of a struct
  std::map<irep_idt, std::unique_ptr<shadow_nodet>> members;
};

static bool is_scalar(const typet &type)
{
  return type.id() == ID_bool || type.id() == ID_signedbv ||
         type.id() == ID_unsignedbv || type.id() == ID_floatbv ||
         type.id() == ID_fixedbv || type.id() == ID_pointer ||
         type.id() == ID_c_bool || type.id() == ID_c_enum_tag ||
         type.id() == ID_c_bit_field;
}

class uninitialized_checkt
{
public:
  uninitialized_checkt(symbol_table_baset &_symbol_table, irep_idt _function)
    : symbol_table(_symbol_table), ns(_symbol_table), function(_function)
  {
  }

  void operator()(goto_programt &);

protected:
  symbol_table_baset &symbol_table;
  namespacet ns;
  irep_idt function;

  std::map<irep_idt, std::unique_ptr<shadow_nodet>> tracked;

  std::unique_ptr<shadow_nodet>
  make_node(const typet &, const std::string &name, const symbolt &);
  symbol_exprt
  new_shadow(const typet &, const std::string &name, const symbolt &);

  /// The node that \p path refers to, and the index into its elementwise
  /// shadow, if any
  struct resolvedt
  {
    const shadow_nodet *node = nullptr;
    exprt index = nil_exprt();
  };

  resolvedt resolve(const exprt &path) const;

  void collect_reads(
    const exprt &,
    bool address_mode,
    std::vector<exprt> &reads,
    std::set<irep_idt> &address_taken) const;

  void all_leaves(
    const shadow_nodet &,
    bool value,
    const source_locationt &,
    goto_programt &dest) const;
  void
  write(const exprt &lhs, const source_locationt &, goto_programt &dest) const;
};

symbol_exprt uninitialized_checkt::new_shadow(
  const typet &type,
  const std::string &name,
  const symbolt &original)
{
  symbolt symbol{name, type, original.mode};
  symbol.base_name = id2string(original.base_name) + "#initialized";
  symbol.location = original.location;
  symbol.module = original.module;
  symbol.is_lvalue = true;
  symbol.is_file_local = true;
  symbol.is_thread_local = true;
  symbol_table.insert(symbol);
  return symbol.symbol_expr();
}

std::unique_ptr<shadow_nodet> uninitialized_checkt::make_node(
  const typet &type,
  const std::string &name,
  const symbolt &original)
{
  auto node = std::make_unique<shadow_nodet>();

  if(type.id() == ID_struct_tag)
  {
    const auto &struct_type = ns.follow_tag(to_struct_tag_type(type));
    if(!struct_type.components().empty())
    {
      for(const auto &component : struct_type.components())
      {
        node->members[component.get_name()] = make_node(
          component.type(),
          name + "." + id2string(component.get_name()),
          original);
      }
      return node;
    }
  }
  else if(type.id() == ID_array)
  {
    const auto &array_type = to_array_type(type);
    const auto size = numeric_cast<mp_integer>(array_type.size());
    if(
      is_scalar(array_type.element_type()) && size.has_value() && *size >= 1 &&
      *size <= max_elementwise_array_size)
    {
      node->shadow = new_shadow(
        array_typet(bool_typet(), from_integer(*size, size_type())),
        name,
        original);
      node->elementwise = true;
      return node;
    }
  }

  node->shadow = new_shadow(bool_typet(), name, original);
  return node;
}

uninitialized_checkt::resolvedt
uninitialized_checkt::resolve(const exprt &path) const
{
  if(path.id() == ID_symbol)
  {
    auto t_it = tracked.find(to_symbol_expr(path).identifier());
    if(t_it == tracked.end())
      return {};
    return {t_it->second.get(), nil_exprt()};
  }
  else if(path.id() == ID_member)
  {
    const auto &member_expr = to_member_expr(path);
    auto r = resolve(member_expr.struct_op());
    if(r.node == nullptr || r.node->shadow.has_value())
      return r; // untracked, or within a leaf
    auto m_it = r.node->members.find(member_expr.get_component_name());
    if(m_it == r.node->members.end())
      return {};
    return {m_it->second.get(), nil_exprt()};
  }
  else if(path.id() == ID_index)
  {
    const auto &index_expr = to_index_expr(path);
    auto r = resolve(index_expr.array());
    if(r.node == nullptr || !r.node->shadow.has_value())
      return {}; // untracked, or an index into a struct (impossible)
    if(r.node->elementwise && r.index.is_nil())
      return {r.node, index_expr.index()};
    return r;
  }
  else
    return {};
}

static bool is_path(const exprt &expr)
{
  if(expr.id() == ID_symbol)
    return true;
  else if(expr.id() == ID_member)
    return is_path(to_member_expr(expr).struct_op());
  else if(expr.id() == ID_index)
    return is_path(to_index_expr(expr).array());
  else
    return false;
}

static irep_idt root_identifier(const exprt &path)
{
  if(path.id() == ID_symbol)
    return to_symbol_expr(path).identifier();
  else if(path.id() == ID_member)
    return root_identifier(to_member_expr(path).struct_op());
  else if(path.id() == ID_index)
    return root_identifier(to_index_expr(path).array());
  else
    return irep_idt();
}

/// Collects the paths into tracked variables that \p expr reads, and the
/// tracked variables whose address \p expr takes.
/// \param expr: the expression
/// \param address_mode: \p expr is evaluated as an lvalue, not read
/// \param [out] reads: the scalar paths that are read
/// \param [out] address_taken: the tracked variables whose address is taken
void uninitialized_checkt::collect_reads(
  const exprt &expr,
  bool address_mode,
  std::vector<exprt> &reads,
  std::set<irep_idt> &address_taken) const
{
  if(expr.id() == ID_address_of)
  {
    collect_reads(
      to_address_of_expr(expr).object(), true, reads, address_taken);
  }
  else if(expr.id() == ID_dereference)
  {
    collect_reads(
      to_dereference_expr(expr).pointer(), false, reads, address_taken);
  }
  else if(expr.id() == ID_symbol)
  {
    const auto &identifier = to_symbol_expr(expr).identifier();
    if(tracked.find(identifier) != tracked.end())
    {
      if(address_mode)
        address_taken.insert(identifier);
      else if(is_scalar(expr.type()))
        reads.push_back(expr);
    }
  }
  else if(expr.id() == ID_member && is_path(expr))
  {
    if(address_mode)
    {
      const auto root = root_identifier(expr);
      if(tracked.find(root) != tracked.end())
        address_taken.insert(root);
    }
    else if(is_scalar(expr.type()) && resolve(expr).node != nullptr)
      reads.push_back(expr);
  }
  else if(expr.id() == ID_index && is_path(expr))
  {
    // the index is read
    collect_reads(to_index_expr(expr).index(), false, reads, address_taken);

    // collect the indices of the array path
    exprt array = to_index_expr(expr).array();
    while(array.id() == ID_index || array.id() == ID_member)
    {
      if(array.id() == ID_index)
      {
        collect_reads(
          to_index_expr(array).index(), false, reads, address_taken);
        array = to_index_expr(array).array();
      }
      else
        array = to_member_expr(array).struct_op();
    }

    if(address_mode)
    {
      const auto root = root_identifier(expr);
      if(tracked.find(root) != tracked.end())
        address_taken.insert(root);
    }
    else if(is_scalar(expr.type()) && resolve(expr).node != nullptr)
      reads.push_back(expr);
  }
  else if(expr.id() == ID_member)
  {
    collect_reads(
      to_member_expr(expr).struct_op(), address_mode, reads, address_taken);
  }
  else if(expr.id() == ID_index)
  {
    collect_reads(
      to_index_expr(expr).array(), address_mode, reads, address_taken);
    collect_reads(to_index_expr(expr).index(), false, reads, address_taken);
  }
  else if(expr.id() == ID_forall || expr.id() == ID_exists)
  {
    // bound variables are not tracked
  }
  else
  {
    for(const auto &op : expr.operands())
      collect_reads(op, false, reads, address_taken);
  }
}

static exprt constant_shadow(const symbol_exprt &shadow, bool value)
{
  if(shadow.type().id() == ID_array)
  {
    const auto &array_type = to_array_type(shadow.type());
    auto size =
      numeric_cast_v<std::size_t>(to_constant_expr(array_type.size()));
    return array_exprt(
      exprt::operandst(
        size, value ? exprt(true_exprt()) : exprt(false_exprt())),
      array_type);
  }
  else if(value)
    return true_exprt();
  else
    return false_exprt();
}

void uninitialized_checkt::all_leaves(
  const shadow_nodet &node,
  bool value,
  const source_locationt &source_location,
  goto_programt &dest) const
{
  if(node.shadow.has_value())
  {
    dest.add(goto_programt::make_assignment(
      *node.shadow, constant_shadow(*node.shadow, value), source_location));
  }
  else
  {
    for(const auto &member : node.members)
      all_leaves(*member.second, value, source_location, dest);
  }
}

void uninitialized_checkt::write(
  const exprt &lhs,
  const source_locationt &source_location,
  goto_programt &dest) const
{
  auto r = resolve(lhs);
  if(r.node == nullptr)
    return;

  if(r.node->shadow.has_value() && r.node->elementwise && r.index.is_not_nil())
  {
    dest.add(goto_programt::make_assignment(
      index_exprt(*r.node->shadow, r.index, bool_typet()),
      true_exprt(),
      source_location));
  }
  else
    all_leaves(*r.node, true, source_location, dest);
}

void uninitialized_checkt::operator()(goto_programt &body)
{
  // find the local variables to track
  for(const auto &instruction : body.instructions)
  {
    if(!instruction.is_decl())
      continue;

    const auto &symbol_expr = instruction.decl_symbol();
    const auto &identifier = symbol_expr.identifier();
    const std::string identifier_string = id2string(identifier);

    // temporaries are always initialized before they are read
    if(
      identifier_string.find("::$tmp::") != std::string::npos ||
      identifier_string.find(CPROVER_PREFIX) != std::string::npos)
    {
      continue;
    }

    const symbolt *symbol;
    if(ns.lookup(identifier, symbol) || symbol->is_static_lifetime)
      continue;

    if(symbol_expr.type().id() == ID_code)
      continue;

    tracked[identifier] = make_node(
      symbol_expr.type(), identifier_string + "#initialized", *symbol);
  }

  if(tracked.empty())
    return;

  for(auto it = body.instructions.begin(); it != body.instructions.end(); it++)
  {
    std::vector<exprt> reads;
    std::set<irep_idt> address_taken;
    goto_programt after;

    if(it->is_decl())
    {
      auto t_it = tracked.find(it->decl_symbol().identifier());
      if(t_it == tracked.end())
        continue;

      std::vector<const shadow_nodet *> leaves;
      std::function<void(const shadow_nodet &)> get_leaves =
        [&leaves, &get_leaves](const shadow_nodet &node)
      {
        if(node.shadow.has_value())
          leaves.push_back(&node);
        for(const auto &m : node.members)
          get_leaves(*m.second);
      };
      get_leaves(*t_it->second);

      for(auto leaf : leaves)
        after.add(
          goto_programt::make_decl(*leaf->shadow, it->source_location()));

      all_leaves(*t_it->second, false, it->source_location(), after);
    }
    else if(it->is_dead())
    {
      continue;
    }
    else if(it->is_assert())
    {
      // only check user assertions, not the generated ones
      if(it->source_location().get_property_class() != ID_assertion)
        continue;
      collect_reads(it->condition(), false, reads, address_taken);
    }
    else if(it->is_assign())
    {
      collect_reads(it->assign_rhs(), false, reads, address_taken);
      collect_reads(it->assign_lhs(), true, reads, address_taken);
      address_taken.erase(root_identifier(it->assign_lhs()));
      write(it->assign_lhs(), it->source_location(), after);
    }
    else if(it->is_function_call())
    {
      collect_reads(it->call_function(), false, reads, address_taken);
      for(const auto &argument : it->call_arguments())
        collect_reads(argument, false, reads, address_taken);
      if(it->call_lhs().is_not_nil())
      {
        collect_reads(it->call_lhs(), true, reads, address_taken);
        address_taken.erase(root_identifier(it->call_lhs()));
        write(it->call_lhs(), it->source_location(), after);
      }
    }
    else
    {
      it->apply([this, &reads, &address_taken](const exprt &expr)
                { collect_reads(expr, false, reads, address_taken); });
    }

    goto_programt before;

    // variables whose address is taken may be written through pointers
    for(const auto &identifier : address_taken)
      all_leaves(*tracked[identifier], true, it->source_location(), before);

    for(const auto &read : reads)
    {
      auto r = resolve(read);
      if(r.node == nullptr || !r.node->shadow.has_value())
        continue;

      exprt condition =
        r.node->elementwise
          ? exprt(index_exprt(*r.node->shadow, r.index, bool_typet()))
          : exprt(*r.node->shadow);

      if(r.node->elementwise && r.index.is_nil())
        continue; // the array as a whole is not a scalar

      auto source_location = it->source_location();
      source_location.set_property_class("uninitialized");
      source_location.set_comment(
        "variable " + expr2c(read, ns) + " is initialized");
      before.add(goto_programt::make_assertion(condition, source_location));
    }

    if(!before.instructions.empty())
    {
      auto n = before.instructions.size();
      body.insert_before_swap(it, before);
      it = std::next(it, n);
    }

    if(!after.instructions.empty())
    {
      auto n = after.instructions.size();
      body.destructive_insert(std::next(it), after);
      it = std::next(it, n);
    }
  }
}

void uninitialized_check(goto_modelt &goto_model)
{
  const namespacet ns(goto_model.symbol_table);

  for(auto &f : goto_model.goto_functions.function_map)
  {
    if(!f.second.body_available())
      continue;

    // the models of library functions use uninitialized variables
    // to obtain nondeterministic values
    const symbolt *symbol;
    if(!ns.lookup(f.first, symbol) && is_c_library_function(*symbol))
      continue;

    uninitialized_checkt{goto_model.symbol_table, f.first}(f.second.body);
  }

  goto_model.goto_functions.update();
}
