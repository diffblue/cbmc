/*******************************************************************\

Module: C++ Language Type Checking

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/

/// \file
/// C++ Language Type Checking

#include "cpp_typecheck.h"

#include <util/c_types.h>
#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/mathematical_expr.h>
#include <util/pointer_expr.h>
#include <util/simplify_expr.h>
#include <util/source_location.h>
#include <util/std_code.h>
#include <util/symbol_table.h>

#include <ansi-c/builtin_factory.h>
#include <ansi-c/gcc_version.h>

#include "cpp_declarator.h"
#include "cpp_sfinae_context.h"
#include "cpp_util.h"
#include "expr2cpp.h"
#include "itanium_abi_cpp_zero_initializer.h"

cpp_typecheckt::cpp_typecheckt(
  cpp_parse_treet &_cpp_parse_tree,
  symbol_table_baset &_symbol_table,
  const std::string &_module,
  message_handlert &message_handler)
  : c_typecheck_baset(_symbol_table, _module, message_handler),
    cpp_parse_tree(_cpp_parse_tree),
    template_counter(0),
    anon_counter(0),
    disable_access_control(false),
    support_float16_type(false)
{
  if(config.ansi_c.preprocessor == configt::ansi_ct::preprocessort::GCC)
  {
    gcc_versiont gcc_version;
    gcc_version.get("gcc");
    if(
      gcc_version.flavor == gcc_versiont::flavort::GCC &&
      gcc_version.is_at_least(13u))
    {
      support_float16_type = true;
    }
  }
}

cpp_typecheckt::cpp_typecheckt(
  cpp_parse_treet &_cpp_parse_tree,
  symbol_table_baset &_symbol_table1,
  const symbol_table_baset &_symbol_table2,
  const std::string &_module,
  message_handlert &message_handler)
  : c_typecheck_baset(_symbol_table1, _symbol_table2, _module, message_handler),
    cpp_parse_tree(_cpp_parse_tree),
    template_counter(0),
    anon_counter(0),
    disable_access_control(false),
    support_float16_type(false)
{
  if(config.ansi_c.preprocessor == configt::ansi_ct::preprocessort::GCC)
  {
    gcc_versiont gcc_version;
    gcc_version.get("gcc");
    if(
      gcc_version.flavor == gcc_versiont::flavort::GCC &&
      gcc_version.is_at_least(13u))
    {
      support_float16_type = true;
    }
  }
}

void cpp_typecheckt::convert(cpp_itemt &item)
{
  if(item.is_declaration())
    convert(to_cpp_declaration(item));
  else if(item.is_linkage_spec())
    convert(item.get_linkage_spec());
  else if(item.is_namespace_spec())
    convert(item.get_namespace_spec());
  else if(item.is_using())
    convert(item.get_using());
  else if(item.is_static_assert())
    convert(item.get_static_assert());
  else
  {
    error().source_location = item.source_location();
    error() << "unknown parse-tree element: " << item.id() << eom;
    throw 0;
  }
}

bool cpp_typecheckt::is_system_header_file(const std::string &file)
{
  return file.find("/usr/include/") == 0 || file.find("/usr/lib/") == 0 ||
         file.find("/Applications/") == 0 ||
         file.find("\\include\\") != std::string::npos;
}

bool cpp_typecheckt::is_library_body_file(const std::string &file)
{
  return is_system_header_file(file) ||
         file.find("/include/c++/") != std::string::npos;
}

/// typechecking main method
void cpp_typecheckt::typecheck()
{
  // Clear static caches from previous translation units to avoid
  // dangling scope pointers when type-checking multiple files.
  cpp_scopet::clear_static_caches();

  // default linkage is "automatic"
  current_linkage_spec = ID_auto;

  for(const auto &item : cpp_parse_tree.items)
    collect_explicit_specializations(item, "", current_linkage_spec);

  for(auto &item : cpp_parse_tree.items)
  {
    const std::size_t errors_before =
      get_message_handler().get_message_count(messaget::M_ERROR);
    try
    {
      convert(item);
    }
    catch(int)
    {
      report_failed_item(item, errors_before);
    }
  }

  // If errors occurred during the convert loop but we still have
  // declarations to process, the error count may have been
  // incremented. We don't re-throw here; errors will be detected
  // by typecheck_main via the error count.

  // N5008 [except.spec]/9: a deallocation function without an explicit
  // noexcept-specifier is non-throwing (class members:
  // implicit_exception_specifications)
  for(auto it = symbol_table.begin(); it != symbol_table.end(); ++it)
  {
    const symbolt &function = it->second;
    if(
      function.type.id() == ID_code && !function.is_type &&
      (function.base_name == "operator" + id2string(ID_cpp_delete) ||
       function.base_name == "operator" + id2string(ID_cpp_delete_array)) &&
      !function.type.get_bool("#C_explicit_exception_specification") &&
      !function.type.get_bool("#C_noexcept"))
    {
      it.get_writeable_symbol().type.set("#C_noexcept", true);
    }
  }

  provide_standard_stream_objects();
  static_and_dynamic_initialization();

  // Provide models for constexpr functions that are evaluated during
  // method body type-checking. These must be set before
  // typecheck_method_bodies() so that constexpr evaluation uses our
  // models instead of producing nondet values.
  //
  // Wrap the constant in a `code_block { return true; }` rather than
  // assigning a bare `true_exprt()` to `sym.value`.  The latter form
  // makes `convert_function` reject the symbol with
  //   function 'X' is initialized with constant
  // when the symbol is later visited by `typecheck_method_bodies`.
  // The block-with-return form is what `provide_stdlib_bodies` uses
  // for the same override at `do_not_typechecked` time, and it is
  // semantically equivalent for the constexpr-eval consumer
  // (`typecheck_side_effect_function_call` recognises
  // `code_block { return <const> }` and uses the constant).
  for(auto &entry : symbol_table.symbols)
  {
    symbolt &sym = symbol_table.get_writeable_ref(entry.first);
    const std::string name = id2string(sym.name);
    const std::string base = id2string(sym.base_name);
    if(
      (base == "_S_nothrow_relocate" || base == "_S_use_relocate") &&
      name.find("vector") != std::string::npos &&
      is_constexpr_function(sym.name))
    {
      code_blockt block;
      block.add(code_frontend_returnt(true_exprt()));
      sym.value = std::move(block);
      sym.value.type() = sym.type;
    }
  }

  provide_library_source_models();

  typecheck_method_bodies();

  // Classes elaborated while the method bodies were converted (a facet first
  // named in a function body, std::ctype<char> in use_facet<ctype<char>>)
  // declare members of the compiled library, too: give them their models,
  // and convert what their models' conversion queued.
  provide_library_source_models();
  typecheck_method_bodies();

  typecheck_contracts();

  do_not_typechecked();

  // do_not_typechecked() elaborates implicitly-defined / explicitly-defaulted
  // special members (e.g. copy constructors) that were not odr-used until now.
  // Their memberwise base/member initializers odr-use the corresponding
  // base/member constructors ([class.copy.ctor]/14), which may themselves
  // still be deferred template-instance bodies.  Those odr-uses are recorded
  // in odr_used_by_member_initializer; re-run the deferred-body drain (which
  // honours that set) to elaborate them, and re-run do_not_typechecked() in
  // case the freshly elaborated bodies odr-use further implicit members.
  // Iterate to a fixpoint ([temp.inst]/4).
  while(!deferred_method_bodies.empty())
  {
    const std::size_t before = deferred_method_bodies.size();
    typecheck_method_bodies();
    do_not_typechecked();
    if(deferred_method_bodies.size() == before)
      break;
  }

  // N5008 [except.spec]/12.4: the exception specification of a defined
  // function is needed (goto conversion makes a non-throwing one call
  // std::terminate when an exception escapes it)
  {
    std::vector<irep_idt> needed;
    for(const auto &entry : deferred_exception_specifications)
    {
      // an instantiated definition: one whose body was converted (a member
      // of a class template specialization that is never odr-used is not
      // instantiated, [temp.inst]/11)
      const symbolt *function = symbol_table.lookup(entry.first);
      if(function != nullptr && function->value.get_bool("#cpp_converted"))
      {
        needed.push_back(entry.first);
      }
    }
    for(const auto &function : needed)
    {
      needed_exception_specification(function);
    }
    if(!needed.empty())
    {
      typecheck_method_bodies();
      do_not_typechecked();
    }
  }

  // N5008 [basic.start.dynamic]/1: the variables first instantiated in the
  // bodies (variable template specializations, static data members of class
  // template specializations) are dynamically initialized as well; their
  // value is a constructor call, not an initial value
  if(!dynamic_initializations.empty())
  {
    static_and_dynamic_initialization();
    typecheck_method_bodies();
    do_not_typechecked();
  }

  // A function-template instance can be left HALF-converted: its eager
  // conversion (required for `auto` return-type deduction,
  // [dcl.spec.auto.general]/15) ran nested inside overload-candidate matching
  // and was absorbed by the SFINAE machinery -- leaving a raw body, an
  // undeduced return type, and a methods_seen entry that blocks
  // re-queueing (std::forward<int&> instantiated from
  // _Function_handler::_M_invoke).  Calls were built against the
  // half-symbol, so at goto conversion it is a bodyless callee and the
  // std::function invocation havocs.  [temp.inst]/5: the odr-used
  // specialization must be instantiated; finish such conversions here,
  // to a fixpoint (a retry can instantiate further templates).
  std::set<irep_idt> pending;
  for(std::size_t rounds = 0; rounds < 5; ++rounds)
  {
    pending.clear();
    for(const auto &entry : symbol_table)
    {
      const symbolt &sym = entry.second;
      // Restricted to bodies from SYSTEM HEADERS: the half-converted
      // state arises from stdlib instances (std::forward et al.)
      // whose eager conversion ran under candidate matching; bodies
      // converted through paths that do not stamp #cpp_converted
      // (e.g. nested lambdas) must not be re-converted.
      const std::string sym_file = id2string(sym.location.get_file());
      const bool system_header = is_system_header_file(sym_file);
      // A speculatively instantiated candidate (speculative_instances) is
      // not half-converted: its body is held back until something refers
      // to it, and is otherwise never instantiated ([temp.inst]/11).
      if(
        system_header && sym.type.id() == ID_code &&
        sym.value.id() == ID_code && sym.mode == ID_cpp &&
        !sym.value.get_bool("#cpp_converted") && !sym.is_type &&
        functions_being_typechecked.count(sym.name) == 0 &&
        deferred_method_bodies.find(sym.name) == deferred_method_bodies.end() &&
        speculative_instances.count(sym.name) == 0)
      {
        pending.insert(entry.first);
      }
    }
    // N5008 [temp.inst]/11: only a specialization that is odr-used -- one
    // that a converted body or initializer refers to -- is instantiated.
    // Finishing every half-converted function instantiated the definitions
    // of members nothing calls, such as the converting constructor
    // `_Iterator(_Iterator<!_Const>) requires _Const' of the non-const
    // iterator of libstdc++'s transform_view, whose body is ill-formed
    // there.  A conversion that fails is an error.
    const std::set<irep_idt> to_finish = referenced_identifiers(pending);
    if(to_finish.empty())
      break;
    for(const auto &id : to_finish)
      convert_function(symbol_table.get_writeable_ref(id));
    typecheck_method_bodies();
    // N5008 [class.copy.ctor]/14, [temp.inst]/4: the bodies finished in
    // this round may odr-use implicitly-defined special members (the
    // comparator copy in `_Rb_tree_key_compare(const _Key_compare&)`)
    // that no earlier phase used; elaborate them now.  Previously the
    // not-yet-used ones had already been cleared at the end of the first
    // do_not_typechecked() pass, so such a late use hit a bodiless
    // `less<int>::less(const less&)` (havoc, "no body for callee").
    do_not_typechecked();
  }
  // the rest is not odr-used: it stays a declaration
  for(const auto &id : pending)
  {
    symbolt &sym = symbol_table.get_writeable_ref(id);
    if(sym.value.id() == ID_code && !sym.value.get_bool("#cpp_converted"))
      sym.value.make_nil();
  }

  // N5008 [temp.inst]/11: candidate instances that a converted body does
  // refer to after all are instantiated now; the rest are not
  while(release_referenced_held_back_bodies())
    typecheck_method_bodies();
  drop_unreferenced_held_back_bodies();

  // every class of the translation unit is known now; the deallocation
  // functions of the delete-expressions may instantiate bodies with further
  // run-time type queries
  resolve_dynamic_deallocations();
  resolve_runtime_type_queries();

  // N5008 [dcl.fct.def.default]/5, [dcl.fct.def.default]/5: an
  // implicitly-defined special member that is never odr-used is not defined at
  // all; clear the remaining placeholders once every body has been elaborated.
  clear_not_typechecked();

  // N5008 [temp.inst]/11: a member whose body was DEFERRED and never
  // odr-used shall not be implicitly instantiated.  Its symbol still
  // carries the RAW (un-type-checked) parse tree; goto conversion cannot
  // consume that (operands keep parse-level types -- the
  // char_traits::to_int_type / basic_string::find shapes the demotion
  // sweep below used to catch).  Clear the values so these members are
  // cleanly bodiless; the deferral map itself is left intact for
  // diagnostics.
  for(const auto &entry : deferred_method_bodies)
  {
    symbolt *sym = symbol_table.get_writeable(entry.first);
    if(
      sym != nullptr && sym->value.is_not_nil() &&
      !sym->value.get_bool("#cpp_converted"))
      sym->value.make_nil();
  }

  // the variables instantiated by the bodies finished since
  if(!dynamic_initializations.empty())
    static_and_dynamic_initialization();

  // N5008 [basic.start.static]/2, [dcl.init.general]/6: a variable with
  // static storage duration is zero-initialized.  Without a value, linking
  // fills it with zero bits (static_lifetime_init), but the null member
  // pointer value of a pointer to data member is -1 in the Itanium C++ ABI;
  // give such variables their C++ zero value.
  {
    const namespacet ns{symbol_table};
    std::vector<irep_idt> to_initialize;
    for(const auto &entry : symbol_table)
    {
      const symbolt &sym = entry.second;
      if(
        sym.is_type || sym.is_macro || sym.is_extern ||
        !sym.is_static_lifetime || sym.value.is_not_nil() ||
        sym.type.id() == ID_code || sym.mode != ID_cpp)
      {
        continue;
      }
      if(contains_pointer_to_data_member(sym.type, ns))
        to_initialize.push_back(entry.first);
    }
    for(const auto &id : to_initialize)
    {
      symbolt &sym = symbol_table.get_writeable_ref(id);
      auto zero = itanium_abi_cpp_zero_initializer(sym.type, sym.location, ns);
      if(zero.has_value())
        sym.value = std::move(*zero);
    }
  }

  provide_stdlib_bodies();

  resolve_function_aliases();

  clean_up();

  lower_member_function_pointers();
}

const struct_typet &cpp_typecheckt::this_struct_type()
{
  const exprt &this_expr = cpp_scopes.current_scope().this_expr;

  CHECK_RETURN(this_expr.is_not_nil());
  CHECK_RETURN(this_expr.type().id() == ID_pointer);

  const typet &t = to_pointer_type(this_expr.type()).base_type();
  CHECK_RETURN(t.id() == ID_struct_tag);
  return follow_tag(to_struct_tag_type(t));
}

std::string cpp_typecheckt::to_string(const exprt &expr)
{
  return expr2cpp(expr, *this);
}

std::string cpp_typecheckt::to_string(const typet &type)
{
  return type2cpp(type, *this);
}

bool cpp_typecheckt::empty_brace_value_initializes_scalar() const
{
  // C++ [dcl.init.list]/3.11: an empty braced-init-list `{}` for a
  // scalar performs value-initialization, yielding the scalar's
  // zero value.  This is a C++11 feature; CBMC accepts it in all
  // C++ modes for consistency with other permissive extensions.
  return true;
}

void cpp_typecheckt::typecheck_contracts()
{
  // Collect symbols to process (avoid modifying symbol table while iterating)
  std::vector<irep_idt> symbols_with_contracts;
  for(const auto &entry : symbol_table.symbols)
  {
    if(
      entry.second.type.id() == ID_code &&
      to_code_with_contract_type(entry.second.type).has_contract())
    {
      symbols_with_contracts.push_back(entry.first);
    }
  }

  for(const auto &id : symbols_with_contracts)
  {
    symbolt &symbol = symbol_table.get_writeable_ref(id);
    code_with_contract_typet code_type =
      to_code_with_contract_type(symbol.type);

    // Enter the function's scope so that parameter names resolve
    cpp_save_scopet saved_scope(cpp_scopes);
    cpp_scopes.set_scope(symbol.name);

    binding_exprt::variablest parameter_symbols;

    const auto &return_type = code_type.return_type();
    bool added_return_value = false;
    if(return_type.id() != ID_empty)
    {
      parameter_symbols.emplace_back(
        CPROVER_PREFIX "return_value", return_type);

      // Add __CPROVER_return_value to the symbol table and scope
      // so that type-checking of ensures clauses can resolve it.
      symbolt rv_symbol{};
      rv_symbol.name = CPROVER_PREFIX "return_value";
      rv_symbol.base_name = CPROVER_PREFIX "return_value";
      rv_symbol.type = return_type;
      rv_symbol.mode = symbol.mode;
      rv_symbol.is_lvalue = true;
      auto result = symbol_table.insert(std::move(rv_symbol));
      if(result.second)
      {
        added_return_value = true;
        cpp_scopes.put_into_scope(result.first);
      }
    }

    for(const auto &p : code_type.parameters())
    {
      if(!p.get_identifier().empty())
        parameter_symbols.emplace_back(p.get_identifier(), p.type());
    }

    for(auto &req : code_type.c_requires())
    {
      typecheck_expr(req);
      implicit_typecast_bool(req);
      lambda_exprt lambda{parameter_symbols, req};
      lambda.add_source_location() = req.source_location();
      req.swap(lambda);
    }

    for(auto &ens : code_type.c_ensures())
    {
      typecheck_expr(ens);
      implicit_typecast_bool(ens);
      lambda_exprt lambda{parameter_symbols, ens};
      lambda.add_source_location() = ens.source_location();
      ens.swap(lambda);
    }

    // N5008 [basic.contract.eval]/2: which evaluation semantic is used is
    // implementation-defined.  In C++26 mode CBMC uses enforce: the
    // contract assertions of a definition are checked (properties
    // "precondition" and "postcondition").  In earlier modes pre() and
    // post() are a CBMC extension used by goto-instrument's contracts.
    if(
      config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP26 &&
      symbol.value.is_not_nil())
    {
      instrument_function_contract_assertions(symbol, code_type);
    }

    // Create a dedicated contract symbol
    symbolt contract_sym;
    contract_sym.name = "contract::" + id2string(symbol.name);
    contract_sym.base_name = symbol.base_name;
    contract_sym.pretty_name = symbol.pretty_name;
    contract_sym.is_property = true;
    contract_sym.type = code_type;
    contract_sym.mode = symbol.mode;
    contract_sym.module = module;
    contract_sym.location = symbol.location;

    symbol_table.insert(std::move(contract_sym));

    // Remove contracts from the original symbol
    symbol.type.remove(ID_C_spec_requires);
    symbol.type.remove(ID_C_spec_ensures);
    symbol.type.remove(ID_C_spec_assigns);
    symbol.type.remove(ID_C_spec_frees);

    // Clean up temporary __CPROVER_return_value symbol
    if(added_return_value)
      symbol_table.remove(CPROVER_PREFIX "return_value");
  }
}

void cpp_typecheckt::report_failed_item(
  const cpp_itemt &item,
  std::size_t errors_before)
{
  if(
    get_message_handler().get_message_count(messaget::M_ERROR) != errors_before)
  {
    return;
  }
  error().source_location = item.source_location();
  error() << "C++ front-end could not type-check this declaration" << eom;
}

bool cpp_typecheck(
  cpp_parse_treet &cpp_parse_tree,
  symbol_table_baset &symbol_table,
  const std::string &module,
  message_handlert &message_handler)
{
  cpp_typecheckt cpp_typecheck(
    cpp_parse_tree, symbol_table, module, message_handler);
  return cpp_typecheck.typecheck_main();
}

bool cpp_typecheck(
  exprt &expr,
  message_handlert &message_handler,
  const namespacet &ns)
{
  const unsigned errors_before =
    message_handler.get_message_count(messaget::M_ERROR);

  symbol_tablet symbol_table;
  cpp_parse_treet cpp_parse_tree;

  cpp_typecheckt cpp_typecheck(
    cpp_parse_tree, symbol_table, ns.get_symbol_table(), "", message_handler);

  try
  {
    cpp_typecheck.typecheck_expr(expr);
  }

  catch(int)
  {
    cpp_typecheck.error();
  }

  catch(const char *e)
  {
    cpp_typecheck.error() << e << messaget::eom;
  }

  catch(const std::string &e)
  {
    cpp_typecheck.error() << e << messaget::eom;
  }

  catch(const invalid_source_file_exceptiont &e)
  {
    cpp_typecheck.error().source_location = e.get_source_location();
    cpp_typecheck.error() << e.get_reason() << messaget::eom;
  }

  return message_handler.get_message_count(messaget::M_ERROR) != errors_before;
}

/// Whether evaluating \p expr reads the value of a variable
/// ([conv.lval]): naming an object to take its address does not, nor does
/// naming a function.
static bool reads_variable(const exprt &expr, const namespacet &ns);

/// Whether the designator \p object of an address-of expression reads the
/// value of a variable: only its subscripts and the pointers it dereferences
/// do.
static bool designator_reads_variable(const exprt &object, const namespacet &ns)
{
  if(object.id() == ID_symbol)
    return false;
  if(object.id() == ID_member)
    return designator_reads_variable(to_member_expr(object).compound(), ns);
  if(object.id() == ID_index)
  {
    return designator_reads_variable(to_index_expr(object).array(), ns) ||
           reads_variable(to_index_expr(object).index(), ns);
  }
  if(object.id() == ID_dereference)
    return reads_variable(to_dereference_expr(object).pointer(), ns);
  return reads_variable(object, ns);
}

static bool reads_variable(const exprt &expr, const namespacet &ns)
{
  if(expr.id() == ID_address_of)
    return designator_reads_variable(to_address_of_expr(expr).object(), ns);
  if(expr.id() == ID_symbol)
    return expr.type().id() != ID_code;
  for(const auto &op : expr.operands())
  {
    if(reads_variable(op, ns))
      return true;
  }
  return false;
}

/// Initialization of static objects:
///
/// "Objects with static storage duration (3.7.1) shall be zero-initialized
/// (8.5) before any other initialization takes place. Zero-initialization
/// and initialization with a constant expression are collectively called
/// static initialization; all other initialization is dynamic
/// initialization. Objects of POD types (3.9) with static storage duration
/// initialized with constant expressions (5.19) shall be initialized before
/// any dynamic initialization takes place. Objects with static storage
/// duration defined in namespace scope in the same translation unit and
/// dynamically initialized shall be initialized in the order in which their
/// definition appears in the translation unit. [Note: 8.5.1 describes the
/// order in which aggregate members are initialized. The initialization
/// of local static objects is described in 6.7. ]"
void cpp_typecheckt::static_and_dynamic_initialization()
{
  code_blockt init_block; // Dynamic Initialization Block

  disable_access_control = true;

  for(const irep_idt &d_it : dynamic_initializations)
  {
    symbolt &symbol = symbol_table.get_writeable_ref(d_it);

    if(symbol.is_extern)
      continue;

    // PODs with constant initializers are statically initialized.
    // PODs with non-constant initializers (e.g., function calls)
    // need dynamic initialization in declaration order.
    if(cpp_is_pod(symbol.type))
    {
      // Check if the initializer contains side effects (function
      // calls, etc.) that require dynamic initialization.
      bool has_side_effect = false;
      if(symbol.value.is_not_nil())
      {
        symbol.value.visit_pre(
          [&has_side_effect](const exprt &e)
          {
            if(e.id() == ID_side_effect)
              has_side_effect = true;
          });
      }

      // N5008 [class.default.ctor]/3 + [basic.start.static]: a class with a
      // default member initializer (NSDMI) has a non-trivial default
      // constructor.  A value-less namespace-scope definition (`Q g;` for
      // `struct Q { int t = 5; };`, or an enclosing class that has such a
      // class as a member/array element) must run that constructor so the
      // NSDMI is applied; merely zero-initializing it (the effect of skipping
      // it here) would leave the member at 0 instead of its declared default.
      // Route such a definition to the default-constructor path below.
      // Members with an explicit initializer are unaffected (the initializer
      // overrides the NSDMI, [class.base.init]/10).
      const bool needs_default_ctor =
        symbol.value.is_nil() && has_default_member_initializer(symbol.type);

      // N5008 [basic.start.static]/2: a variable is constant-initialized
      // when its initializer is a constant expression -- also one reading
      // a const variable usable in constant expressions ([expr.const]/4,
      // `const int k = 3; int b = k + 1;') -- and then initialized
      // statically, before any dynamic initialization.  __CPROVER_initialize
      // assigns static initializers in an order of its own, so such an
      // initializer must not read another variable: fold the values of the
      // const variables into it.  An initializer that still reads a
      // variable (`int aa = zz + 1;' with zz not const) is dynamic
      // initialization, which [basic.start.dynamic]/3 orders as the
      // definitions within the translation unit.
      if(!has_side_effect && !needs_default_ctor)
      {
        if(symbol.value.is_nil())
          continue;
        exprt folded = symbol.value;
        propagate_constants(folded, symbol_table);
        simplify(folded, *this);
        if(
          !has_subexpr(folded, ID_side_effect) &&
          !reads_variable(folded, *this))
        {
          symbol.value = std::move(folded);
          continue;
        }
      }
    }

    DATA_INVARIANT(symbol.is_static_lifetime, "should be static");
    DATA_INVARIANT(!symbol.is_type, "should not be a type");
    DATA_INVARIANT(symbol.type.id() != ID_code, "should not be code");

    exprt symbol_expr = cpp_symbol_expr(symbol);

    // initializer given?
    if(symbol.value.is_not_nil())
    {
      if(symbol.value.id() == ID_code)
      {
        // This will be a constructor call,
        // which we execute.
        init_block.add(to_code(symbol.value));
      }
      else
      {
        // POD with non-constant initializer: create assignment
        init_block.add(code_frontend_assignt(symbol_expr, symbol.value));
      }

      // Make it nil to get zero initialization by
      // __CPROVER_initialize
      symbol.value.make_nil();
    }
    else
    {
      // use default constructor
      exprt::operandst ops;

      auto call = cpp_constructor(symbol.location, symbol_expr, ops);

      if(call.has_value())
        init_block.add(call.value());
    }
  }

  dynamic_initializations.clear();

  // Create the dynamic initialization procedure, or, for the variables
  // instantiated since (N5008 [basic.start.dynamic]/1: the initialization of
  // an implicitly instantiated specialization is unordered), extend it
  const irep_idt init_name = "#cpp_dynamic_initialization#" + id2string(module);
  if(symbolt *existing = symbol_table.get_writeable(init_name))
  {
    for(auto &statement : init_block.statements())
      to_code_block(to_code(existing->value)).add(std::move(statement));
  }
  else
  {
    symbolt init_symbol{
      init_name, code_typet({}, typet(ID_constructor)), ID_cpp};
    init_symbol.base_name = init_name;
    init_symbol.value.swap(init_block);
    init_symbol.module = module;

    symbol_table.insert(std::move(init_symbol));
  }

  disable_access_control = false;
}

void cpp_typecheckt::do_not_typechecked()
{
  bool cont;

  do
  {
    cont = false;

    for(auto it = symbol_table.begin(); it != symbol_table.end(); ++it)
    {
      const symbolt &symbol = it->second;

      if(
        symbol.value.id() == ID_cpp_not_typechecked &&
        symbol.value.get_bool(ID_is_used))
      {
        DATA_INVARIANT(symbol.type.id() == ID_code, "must be code");
        exprt value = symbol.value;

        if(symbol.base_name == "operator=")
        {
          cpp_declaratort declarator;
          declarator.add_source_location() = symbol.location;
          // the implicit MOVE assignment operator ([class.copy.assign]/5)
          // takes `X &&'
          const auto &parameters = to_code_type(symbol.type).parameters();
          const bool is_move =
            parameters.size() == 2 && is_rvalue_reference(parameters[1].type());
          default_assignop_value(
            lookup(symbol.type.get(ID_C_member_name)), declarator, is_move);
          value.swap(declarator.value());
          cont = true;
        }
        else if(symbol.value.operands().size() == 1)
        {
          value = to_unary_expr(symbol.value).op();
          cont = true;
        }
        else
          UNREACHABLE; // Don't know what to do!

        symbolt &writable_symbol = it.get_writeable_symbol();
        writable_symbol.value.swap(value);
        // N5008 [class.copy.ctor]/10, [class.copy.assign]/7: an implicitly
        // declared copy/move constructor or assignment operator is defined
        // as DELETED when a subobject's corresponding operation is deleted
        // or inaccessible -- e.g. the copy assignment of a class holding a
        // move-only member.  Such a member is marked used as soon as it is
        // a candidate of an overload resolution that selects the move
        // operation; generating its memberwise body then failed
        // ("member 'prog::operator=(...)' is not accessible").  An implicit
        // special member whose definition fails is left without a body.
        const bool implicit_special =
          writable_symbol.type.get_bool("#is_implicit_assign") ||
          writable_symbol.type.get_bool("#is_implicit_ctor");
        if(implicit_special)
        {
          const std::size_t errors_before =
            get_message_handler().get_message_count(messaget::M_ERROR);
          try
          {
            sfinae_contextt sfinae_guard{*this};
            convert_function(writable_symbol);
          }
          catch(...)
          {
            get_message_handler().set_message_count(
              messaget::M_ERROR, errors_before);
            symbol_table.get_writeable_ref(writable_symbol.name)
              .value.make_nil();
          }
        }
        else
          convert_function(writable_symbol);
      }
    }
  } while(cont);
}

void cpp_typecheckt::clear_not_typechecked()
{
  for(auto it = symbol_table.begin(); it != symbol_table.end(); ++it)
  {
    if(it->second.value.id() == ID_cpp_not_typechecked)
      it.get_writeable_symbol().value.make_nil();
  }
}

/// Whether \p irep, including its named subs (the C++ front end keeps parts
/// of new- and delete-expressions there), refers to a symbol of \p targets.
static bool refers_to_alias(
  const irept &irep,
  const std::unordered_map<irep_idt, symbol_exprt> &targets)
{
  if(irep.id() == ID_symbol && targets.count(irep.get(ID_identifier)) != 0)
    return true;
  for(const auto &sub : irep.get_sub())
    if(refers_to_alias(sub, targets))
      return true;
  for(const auto &named_sub : irep.get_named_sub())
    if(refers_to_alias(named_sub.second, targets))
      return true;
  return false;
}

/// Replace every reference in \p irep to a function of \p targets by a
/// reference to the function it maps to.
static void replace_alias_references(
  irept &irep,
  const std::unordered_map<irep_idt, symbol_exprt> &targets)
{
  if(irep.id() == ID_symbol)
  {
    const auto it = targets.find(irep.get(ID_identifier));
    if(it != targets.end())
    {
      exprt &expr = static_cast<exprt &>(irep);
      const source_locationt source_location = expr.source_location();
      expr = it->second;
      if(source_location.is_not_nil())
        expr.add_source_location() = source_location;
      return;
    }
  }
  for(auto &sub : irep.get_sub())
    if(refers_to_alias(sub, targets))
      replace_alias_references(sub, targets);
  for(auto &named_sub : irep.get_named_sub())
    if(refers_to_alias(named_sub.second, targets))
      replace_alias_references(named_sub.second, targets);
}

/// GCC's __attribute__((alias("t"))) on a function declaration declares
/// another name for the function whose assembler name is t, which the
/// translation unit defines: a call of the alias runs t, and both have the
/// same address.  As the C front end does (c_typecheck_baset::typecheck_symbol
/// follows the alias), every reference to such an alias is replaced by a
/// reference to its target, once all function bodies are known.  The
/// assembler name of a function with C language linkage is its name; those
/// of other functions are mangled (Itanium C++ ABI), which is not modelled:
/// an alias of such a name remains a function without a body.
void cpp_typecheckt::resolve_function_aliases()
{
  std::unordered_map<irep_idt, symbol_exprt> targets;
  for(const auto &alias : function_aliases)
  {
    const symbolt *alias_symbol = symbol_table.lookup(alias.first);
    if(alias_symbol == nullptr)
      continue;
    if(alias_symbol->value.is_not_nil())
    {
      // GCC: "defined both normally and as 'alias' attribute"
      error().source_location = alias_symbol->location;
      error() << "alias '" << alias_symbol->display_name()
              << "' must not be defined" << eom;
      continue;
    }
    const symbolt *target = symbol_table.lookup(alias.second);
    if(target == nullptr || target->is_type || target->type.id() != ID_code)
    {
      warning().source_location = alias_symbol->location;
      warning() << "alias target '" << alias.second << "' of '"
                << alias_symbol->display_name()
                << "' is not a function with C language linkage" << eom;
      continue;
    }
    if(target->value.is_nil())
    {
      // GCC and Clang reject an alias of a function that the translation
      // unit does not define
      error().source_location = alias_symbol->location;
      error() << "alias '" << alias_symbol->display_name()
              << "' of undefined function '" << alias.second << "'" << eom;
      continue;
    }
    if(alias_symbol->type != target->type)
    {
      warning().source_location = alias_symbol->location;
      warning() << "alias '" << alias_symbol->display_name()
                << "' and its target '" << alias.second
                << "' have different types" << eom;
      continue;
    }
    targets.emplace(alias.first, target->symbol_expr());
  }
  if(targets.empty())
    return;

  for(auto it = symbol_table.begin(); it != symbol_table.end(); ++it)
  {
    if(
      it->second.value.is_not_nil() &&
      refers_to_alias(it->second.value, targets))
    {
      replace_alias_references(it.get_writeable_symbol().value, targets);
    }
  }
}

void cpp_typecheckt::clean_up()
{
  auto it = symbol_table.begin();

  while(it != symbol_table.end())
  {
    auto cur_it = it;
    it++;

    const symbolt &symbol = cur_it->second;

    // erase templates and all member functions that have not been converted
    if(symbol.type.get_bool(ID_is_template))
    {
      symbol_table.erase(cur_it);
      continue;
    }
    else if(symbol.type.id() == ID_code)
    {
      if(deferred_typechecking.find(symbol.name) != deferred_typechecking.end())
      {
        symbol_table.get_writeable_ref(symbol.name).value.make_nil();
      }
      // N5008 [dcl.fct]/17 + [basic.scope.param]: a parameter's name is
      // local to its function definition.  A function left without a body
      // (declared only, or a member of a class template instance that was
      // never odr-used) has no parameter objects: as for a declaration
      // (cpp_declarator_convertert), its parameters need no identifiers,
      // and one without a symbol (a parse-level name such as "_m") is
      // removed -- the goto program's parameter identifiers must name
      // symbols ([goto_functionst::validate]).
      if(cur_it->second.value.is_nil())
      {
        code_typet &code_type =
          to_code_type(cur_it.get_writeable_symbol().type);
        for(auto &parameter : code_type.parameters())
        {
          if(
            !parameter.get_identifier().empty() &&
            !symbol_table.has_symbol(parameter.get_identifier()))
          {
            parameter.set_identifier(irep_idt());
          }
        }
      }
      continue;
    }
    else if(
      deferred_typechecking.find(symbol.name) != deferred_typechecking.end())
    {
      // Member functions in template scopes that were never instantiated.
      // Clear the un-typechecked body but keep the symbol so that
      // goto conversion can create a no-body stub if it's referenced.
      symbol_table.get_writeable_ref(symbol.name).value.make_nil();
      continue;
    }
    else if(symbol.type.id() == ID_struct || symbol.type.id() == ID_union)
    {
      // remove methods from 'components'
      struct_union_typet &struct_union_type =
        to_struct_union_type(cur_it.get_writeable_symbol().type);

      const struct_union_typet::componentst &components =
        struct_union_type.components();

      struct_union_typet::componentst data_members;
      data_members.reserve(components.size());

      struct_union_typet::componentst &function_members =
        (struct_union_typet::componentst &)(struct_union_type.add(ID_methods)
                                              .get_sub());

      function_members.reserve(components.size());

      for(const auto &compo_it : components)
      {
        if(compo_it.get_bool(ID_is_static) || compo_it.get_bool(ID_is_type))
        {
          // skip it
        }
        else if(compo_it.type().id() == ID_code)
        {
          function_members.push_back(compo_it);
        }
        else
        {
          data_members.push_back(compo_it);
        }
      }

      struct_union_type.components().swap(data_members);
    }
  }
}

bool cpp_typecheckt::builtin_factory(const irep_idt &identifier)
{
  return ::builtin_factory(
    identifier, support_float16_type, symbol_table, get_message_handler());
}

bool cpp_typecheckt::contains_cpp_name(const exprt &expr)
{
  if(expr.id() == ID_cpp_name || expr.id() == ID_cpp_declaration)
    return true;

  for(const exprt &op : expr.operands())
  {
    if(contains_cpp_name(op))
      return true;
  }
  return false;
}
