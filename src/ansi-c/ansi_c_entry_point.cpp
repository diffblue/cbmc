/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "ansi_c_entry_point.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/symbol_table_base.h>

#include <goto-programs/goto_functions.h>
#include <goto-programs/initialize_function.h>

#include <linking/static_lifetime_init.h>

#include "c_nondet_symbol_factory.h"
#include "expr2c.h"

exprt::operandst build_function_environment(
  const code_typet::parameterst &parameters,
  code_blockt &init_code,
  symbol_table_baset &symbol_table,
  const c_object_factory_parameterst &object_factory_parameters)
{
  exprt::operandst main_arguments;
  main_arguments.resize(parameters.size());

  for(std::size_t param_number=0;
      param_number<parameters.size();
      param_number++)
  {
    const code_typet::parametert &p=parameters[param_number];
    const irep_idt base_name=p.get_base_name().empty()?
      ("argument#"+std::to_string(param_number)):p.get_base_name();

    main_arguments[param_number] = c_nondet_symbol_factory(
      init_code,
      symbol_table,
      base_name,
      p.type(),
      p.source_location(),
      object_factory_parameters,
      lifetimet::AUTOMATIC_LOCAL);
  }

  return main_arguments;
}

/// Whether the argument count `argc` can be passed to a parameter of `main`
/// of type \p type
static bool is_argc_parameter_type(const typet &type)
{
  return type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
         type.id() == ID_c_bool || type.id() == ID_c_enum_tag;
}

/// Add the symbol `argc'`, the argument count passed to `main`, to
/// \p symbol_table, and the assumptions on its value to \p init_code.
/// \param [in,out] init_code: code of the start function
/// \param [in,out] symbol_table: the symbol table of the program
/// \param message_handler: the message handler
/// \return the symbol, or an empty optional if an error was reported
static std::optional<symbol_exprt> add_argc(
  code_blockt &init_code,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler)
{
  symbolt argc_symbol{"argc'", signed_int_type(), ID_C};
  argc_symbol.base_name = "argc'";
  argc_symbol.is_static_lifetime = true;
  argc_symbol.is_lvalue = true;

  auto r = symbol_table.insert(argc_symbol);
  if(!r.second && r.first != argc_symbol)
  {
    messaget message(message_handler);
    message.error() << "argc already exists but is not usable" << messaget::eom;
    return {};
  }

  const symbol_exprt argc = argc_symbol.symbol_expr();

  // Assume argc is at least zero. Note that we don't assume it's
  // at least one, since this isn't guaranteed, as exemplified by
  // https://www.qualys.com/2022/01/25/cve-2021-4034/pwnkit.txt
  // The C standard only guarantees "The value of argc shall be
  // nonnegative." and "argv[argc] shall be a null pointer."
  init_code.add(code_assumet{
    binary_relation_exprt{argc, ID_ge, from_integer(0, argc.type())}});

  if(config.ansi_c.max_argc.has_value())
  {
    init_code.add(code_assumet{binary_relation_exprt{
      argc, ID_le, from_integer(*config.ansi_c.max_argc, argc.type())}});
  }

  // record argc as an input
  init_code.add(code_inputt{"argc", argc});

  return argc;
}

/// Add the symbol `argv'`, the array of `argc + 1` pointers that the argument
/// vector passed to `main` points to, to \p symbol_table, and the assignment
/// of a null pointer to `argv'[argc']` to \p init_code.
/// \param argc: the symbol `argc'`
/// \param [in,out] init_code: code of the start function
/// \param [in,out] symbol_table: the symbol table of the program
/// \param message_handler: the message handler
/// \return the symbol, or an empty optional if an error was reported
static std::optional<symbol_exprt> add_argv(
  const symbol_exprt &argc,
  code_blockt &init_code,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler)
{
  // we make the type of this thing an array of pointers
  // need to add one to the size -- the array is terminated
  // with NULL
  const plus_exprt size_expr{argc, from_integer(1, argc.type())};
  const array_typet argv_type{pointer_type(char_type()), size_expr};

  symbolt argv_symbol{"argv'", argv_type, ID_C};
  argv_symbol.base_name = "argv'";
  argv_symbol.is_static_lifetime = true;
  argv_symbol.is_lvalue = true;

  auto r = symbol_table.insert(argv_symbol);
  if(!r.second && r.first != argv_symbol)
  {
    messaget message(message_handler);
    message.error() << "argv already exists but is not usable" << messaget::eom;
    return {};
  }

  const symbol_exprt argv = argv_symbol.symbol_expr();

  // assign argv[argc] to NULL
  index_exprt index_expr{
    argv, typecast_exprt::conditional_cast(argc, argv_type.index_type())};
  init_code.add(code_frontend_assignt{
    std::move(index_expr),
    null_pointer_exprt{to_pointer_type(argv_type.element_type())}});
  // disable bounds check on that one
  init_code.statements().back().add_source_location().add_pragma(
    "disable:bounds-check");

  return argv;
}

/// Add the symbols `envp_size'` and `envp'`, the array of pointers that the
/// environment passed to `main` points to, to \p symbol_table, and the
/// assumptions on them to \p init_code.
/// \param [in,out] init_code: code of the start function
/// \param [in,out] symbol_table: the symbol table of the program
/// \param message_handler: the message handler
/// \return the symbol `envp'`, or an empty optional if an error was reported
static std::optional<symbol_exprt> add_envp(
  code_blockt &init_code,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler)
{
  symbolt envp_size_symbol{"envp_size'", size_type(), ID_C};
  envp_size_symbol.base_name = "envp_size'";
  envp_size_symbol.is_static_lifetime = true;
  const symbol_exprt envp_size = envp_size_symbol.symbol_expr();

  if(!symbol_table.insert(std::move(envp_size_symbol)).second)
  {
    messaget message(message_handler);
    message.error() << "failed to insert envp_size symbol" << messaget::eom;
    return {};
  }

  const array_typet envp_type{pointer_type(char_type()), envp_size};
  symbolt envp_symbol{"envp'", envp_type, ID_C};
  envp_symbol.base_name = "envp'";
  envp_symbol.is_static_lifetime = true;
  const symbol_exprt envp = envp_symbol.symbol_expr();

  if(!symbol_table.insert(std::move(envp_symbol)).second)
  {
    messaget message(message_handler);
    message.error() << "failed to insert envp symbol" << messaget::eom;
    return {};
  }

  // assume envp_size is INTMAX-1
  const mp_integer max = to_integer_bitvector_type(envp_size.type()).largest();
  init_code.add(code_assumet{binary_relation_exprt{
    envp_size, ID_le, from_integer(max - 1, envp_size.type())}});

  // assume envp[envp_size] is NULL
  index_exprt index_expr{
    envp, typecast_exprt::conditional_cast(envp_size, envp_type.index_type())};
  init_code.add(code_assumet{equal_exprt{
    std::move(index_expr),
    null_pointer_exprt{to_pointer_type(envp_type.element_type())}}});
  // disable bounds check on that one
  init_code.statements().back().add_source_location().add_pragma(
    "disable:bounds-check");

  return envp;
}

/// The address of the first element of \p array, converted to \p type
static exprt
address_of_first_element(const symbol_exprt &array, const typet &type)
{
  index_exprt index_expr{
    array, from_integer(0, to_array_type(array.type()).index_type())};
  // disable bounds check on that one
  index_expr.add_source_location().add_pragma("disable:bounds-check");

  return typecast_exprt::conditional_cast(address_of_exprt{index_expr}, type);
}

/// Build the arguments of the call of `main` in the start function.
///
/// The start-up code of hosted implementations calls `main` with the argument
/// count, the argument vector and the environment (`argc`, `argv`, `envp`),
/// whatever parameters `main` is defined with. C11 5.1.2.2.1 lists
/// `int main(void)` and `int main(int argc, char *argv[])` "or equivalent",
/// and permits "some other implementation-defined manner"; GCC accepts any
/// parameters (with -Wmain warnings), Clang accepts e.g. `int main(int argc)`.
/// So the first three parameters receive `argc`, `argv` and `envp` if their
/// types permit (an integer type, a pointer type, a pointer type). Any other
/// parameter receives a nondeterministic value, with a warning.
/// \param main_symbol: the function `main`
/// \param [in,out] init_code: code of the start function
/// \param [out] arguments: the arguments of the call of `main`
/// \param [in,out] symbol_table: the symbol table of the program
/// \param message_handler: the message handler
/// \param object_factory_parameters: configuration parameters for the object
///   factory
/// \return true iff an error was reported
static bool generate_main_arguments(
  const symbolt &main_symbol,
  code_blockt &init_code,
  exprt::operandst &arguments,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler,
  const c_object_factory_parameterst &object_factory_parameters)
{
  const code_typet::parameterst &parameters =
    to_code_type(main_symbol.type).parameters();
  arguments.resize(parameters.size());

  const bool pass_argc =
    !parameters.empty() && is_argc_parameter_type(parameters[0].type());
  const bool pass_argv =
    parameters.size() >= 2 && parameters[1].type().id() == ID_pointer;
  const bool pass_envp =
    parameters.size() >= 3 && parameters[2].type().id() == ID_pointer;

  if(pass_argc || pass_argv)
  {
    const auto argc = add_argc(init_code, symbol_table, message_handler);
    if(!argc.has_value())
      return true;

    if(pass_argc)
    {
      arguments[0] =
        typecast_exprt::conditional_cast(*argc, parameters[0].type());
    }

    if(pass_argv)
    {
      const auto argv =
        add_argv(*argc, init_code, symbol_table, message_handler);
      if(!argv.has_value())
        return true;

      arguments[1] = address_of_first_element(*argv, parameters[1].type());
    }
  }

  if(pass_envp)
  {
    const auto envp = add_envp(init_code, symbol_table, message_handler);
    if(!envp.has_value())
      return true;

    arguments[2] = address_of_first_element(*envp, parameters[2].type());
  }

  code_typet::parameterst other_parameters;
  std::vector<std::size_t> other_positions;
  for(std::size_t i = 0; i < parameters.size(); ++i)
  {
    if((i == 0 && pass_argc) || (i == 1 && pass_argv) || (i == 2 && pass_envp))
      continue;

    other_parameters.push_back(parameters[i]);
    if(other_parameters.back().get_base_name().empty())
      other_parameters.back().set_base_name("argument#" + std::to_string(i));
    other_positions.push_back(i);
  }

  if(other_parameters.empty())
    return false;

  messaget message(message_handler);
  message.warning().source_location = main_symbol.location;
  message.warning() << "'main' with signature '"
                    << type2c(main_symbol.type, namespacet{symbol_table})
                    << "' found, which is not one of:\n"
                    << "   int main(void)\n"
                    << "   int main(int argc, char *argv[])\n"
                    << "   int main(int argc, char *argv[], char *envp[])\n"
                    << "using nondeterministic values for parameter"
                    << (other_parameters.size() == 1 ? " " : "s ");
  for(std::size_t i = 0; i < other_parameters.size(); ++i)
  {
    message.warning() << (i == 0 ? "'" : ", '")
                      << other_parameters[i].get_base_name() << '\'';
  }
  message.warning() << messaget::eom;

  const exprt::operandst other_arguments = build_function_environment(
    other_parameters, init_code, symbol_table, object_factory_parameters);
  for(std::size_t i = 0; i < other_positions.size(); ++i)
    arguments[other_positions[i]] = other_arguments[i];

  return false;
}

void record_function_outputs(
  const symbolt &function,
  code_blockt &init_code,
  symbol_table_baset &symbol_table)
{
  bool has_return_value =
    to_code_type(function.type).return_type() != void_type();

  if(has_return_value)
  {
    const symbolt &return_symbol = symbol_table.lookup_ref("return'");

    // record return value
    init_code.add(code_outputt{
      return_symbol.base_name, return_symbol.symbol_expr(), function.location});
  }

  #if 0
  std::size_t i=0;

  for(const auto &p : parameters)
  {
    if(p.get_identifier().empty())
      continue;

    irep_idt identifier=p.get_identifier();

    const symbolt &symbol=symbol_table.lookup(identifier);

    if(symbol.type.id()==ID_pointer)
    {
      codet output(ID_output);
      output.operands().resize(2);

      output.op0()=
        address_of_exprt(
          index_exprt(
            string_constantt(symbol.base_name),
            from_integer(0, index_type())));
      output.op1()=symbol.symbol_expr();
      output.add_source_location()=p.source_location();

      init_code.add(std::move(output));
    }

    i++;
  }
  #endif
}

bool ansi_c_entry_point(
  symbol_table_baset &symbol_table,
  message_handlert &message_handler,
  const c_object_factory_parameterst &object_factory_parameters)
{
  // check if entry point is already there
  if(symbol_table.symbols.find(goto_functionst::entry_point())!=
     symbol_table.symbols.end())
    return false; // silently ignore

  irep_idt main_symbol;

  // find main symbol, if any is given
  if(config.main.has_value())
  {
    auto matches = symbol_table.match_name_or_base_name(*config.main);

    for(auto it = matches.begin(); it != matches.end();) // no ++it
    {
      if((*it)->second.type.id() != ID_code || (*it)->second.is_property)
        it = matches.erase(it);
      else
        ++it;
    }

    if(matches.empty())
    {
      messaget message(message_handler);
      message.error() << "main symbol '" << config.main.value() << "' not found"
                      << messaget::eom;
      return true; // give up
    }

    if(matches.size()>=2)
    {
      messaget message(message_handler);
      message.error() << "main symbol '" << config.main.value()
                      << "' is ambiguous" << messaget::eom;
      return true;
    }

    main_symbol = matches.front()->first;
  }
  else
    main_symbol=ID_main;

  // look it up
  symbol_table_baset::symbolst::const_iterator s_it =
    symbol_table.symbols.find(main_symbol);

  if(s_it==symbol_table.symbols.end())
    return false; // give up silently

  const symbolt &symbol=s_it->second;

  // check if it has a body
  if(symbol.value.is_nil())
  {
    messaget message(message_handler);
    message.error() << "main symbol '" << id2string(main_symbol)
                    << "' has no body" << messaget::eom;
    return false; // give up
  }

  static_lifetime_init(symbol_table, symbol.location);

  return generate_ansi_c_start_function(
    symbol, symbol_table, message_handler, object_factory_parameters);
}

/// Generate a _start function for a specific function
/// \param symbol: The symbol for the function that should be
///   used as the entry point
/// \param symbol_table: The symbol table for the program. The new _start
///   function symbol will be added to this table
/// \param message_handler: The message handler
/// \param object_factory_parameters: configuration parameters for the object
///   factory
/// \return Returns false if the _start method was generated correctly
bool generate_ansi_c_start_function(
  const symbolt &symbol,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler,
  const c_object_factory_parameterst &object_factory_parameters)
{
  PRECONDITION(!symbol.value.is_nil());
  code_blockt init_code;

  // add 'HIDE' label
  init_code.add(code_labelt(CPROVER_PREFIX "HIDE", code_skipt()));

  // build call to initialization function

  {
    symbol_table_baset::symbolst::const_iterator init_it =
      symbol_table.symbols.find(INITIALIZE_FUNCTION);

    if(init_it==symbol_table.symbols.end())
    {
      messaget message(message_handler);
      message.error() << "failed to find " INITIALIZE_FUNCTION " symbol"
                      << messaget::eom;
      return true;
    }

    code_function_callt call_init(init_it->second.symbol_expr());
    call_init.add_source_location()=symbol.location;

    init_code.add(std::move(call_init));
  }

  // build call to main function

  code_function_callt call_main(symbol.symbol_expr());
  call_main.add_source_location()=symbol.location;
  call_main.function().add_source_location()=symbol.location;

  if(to_code_type(symbol.type).return_type() != void_type())
  {
    auxiliary_symbolt return_symbol;
    return_symbol.mode=ID_C;
    return_symbol.is_static_lifetime=false;
    return_symbol.name="return'";
    return_symbol.base_name = "return'";
    return_symbol.type=to_code_type(symbol.type).return_type();

    symbol_table.add(return_symbol);
    call_main.lhs()=return_symbol.symbol_expr();
  }

  const code_typet::parameterst &parameters=
    to_code_type(symbol.type).parameters();

  if(symbol.name==ID_main)
  {
    if(generate_main_arguments(
         symbol,
         init_code,
         call_main.arguments(),
         symbol_table,
         message_handler,
         object_factory_parameters))
    {
      return true;
    }
  }
  else
  {
    // produce nondet arguments
    call_main.arguments() = build_function_environment(
      parameters, init_code, symbol_table, object_factory_parameters);
  }

  init_code.add(std::move(call_main));

  // TODO: add read/modified (recursively in call graph) globals as INPUT/OUTPUT

  record_function_outputs(symbol, init_code, symbol_table);

  // now call destructor functions (a GCC extension)

  for(const auto &symbol_table_entry : symbol_table.symbols)
  {
    const symbolt &symbol = symbol_table_entry.second;

    if(symbol.type.id() != ID_code)
      continue;

    const code_typet &code_type = to_code_type(symbol.type);
    if(
      code_type.return_type().id() == ID_destructor &&
      code_type.parameters().empty())
    {
      code_function_callt destructor_call(symbol.symbol_expr());
      destructor_call.add_source_location() = symbol.location;
      init_code.add(std::move(destructor_call));
    }
  }

  // add the entry point symbol
  symbolt new_symbol{
    goto_functionst::entry_point(), code_typet{{}, void_type()}, symbol.mode};
  new_symbol.base_name = goto_functionst::entry_point();
  new_symbol.value.swap(init_code);

  if(!symbol_table.insert(std::move(new_symbol)).second)
  {
    messaget message(message_handler);
    message.error() << "failed to insert main symbol" << messaget::eom;
    return true;
  }

  return false;
}
