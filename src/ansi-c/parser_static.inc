#include <util/c_types.h>
#include <util/std_code.h>
#include <util/string2int.h>

#include "merged_type.h"

#define YYSTYPE unsigned
#define YYSTYPE_IS_TRIVIAL 1

#define mto(x, y) parser_stack(x).add_to_operands(std::move(parser_stack(y)))
#define mts(x, y) (to_type_with_subtypes(stack_type(x)).move_to_subtypes(stack_type(y)))
#define binary(x, y, l, id, z) { init(x, id); \
  parser_stack(x).add_source_location()=parser_stack(l).source_location(); \
  parser_stack(x).add_to_operands(std::move(parser_stack(y)), std::move(parser_stack(z))); }

/*******************************************************************\

Function: init

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void init(YYSTYPE &expr)
{
  newstack(expr);
}

/*******************************************************************\

Function: init

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

inline static void init(YYSTYPE &expr, const irep_idt &id)
{
  newstack(expr);
  parser_stack(expr).id(id);
}

/*******************************************************************\

Function: set

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

inline static void set(YYSTYPE expr, const irep_idt &id)
{
  parser_stack(expr).id(id);
}

/*******************************************************************\

Function: statement

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void statement(YYSTYPE &expr, const irep_idt &id)
{
  set(expr, ID_code);
  parser_stack(expr).set(ID_statement, id);
}

/*******************************************************************\

Function: merge_types

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void merge_types(irept &dest, irept &src)
{
  #if 0
  std::cout << "D: " << dest.pretty() << '\n';
  std::cout << "S: " << src.pretty() << '\n';
  #endif

  if(src.is_nil())
    return;

  if(dest.is_nil())
  {
    dest=src;
    return;
  }

  if(dest.id()!=ID_merged_type)
  {
    source_locationt location=static_cast<const exprt &>(dest).source_location();
    merged_typet new_type;
    new_type.move_to_subtypes((typet &)(dest));
    dest.swap(new_type);
    static_cast<exprt &>(dest).add_source_location()=location;
  }

  to_type_with_subtypes(static_cast<typet &>(dest)).move_to_subtypes(static_cast<typet &>(src));
}

/*******************************************************************\

Function: merge_types

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

#if 0
static void merge_types(const YYSTYPE dest, const YYSTYPE src)
{
  merge_types(parser_stack(dest), parser_stack(src));
}
#endif

/*******************************************************************\

Function: merge

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static YYSTYPE merge(const YYSTYPE src1, const YYSTYPE src2)
{
  merge_types(parser_stack(src1), parser_stack(src2));
  return src1;
}

/*******************************************************************\

Function: make_subtype

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void make_subtype(typet &dest, typet &src)
{
  // inserts "src" into "dest"
  // e.g., src is a pointer or array,
  // dest is a symbol or type

  // find spot in 'dest' where to insert 'src'

  #if 0
  std::cout << "D: " << dest.pretty() << '\n';
  std::cout << "S: " << src.pretty() << '\n';
  #endif

  PRECONDITION(src.id()==ID_array ||
         src.id()==ID_frontend_pointer ||
         src.id()==ID_code ||
         src.id()==ID_merged_type ||
         src.id()==ID_abstract ||
         src.id()==ID_c_bit_field);

  typet *p=&dest;

  while(true)
  {
    // see if we need to walk down
    typet *sub=p;

    if(p->id()==ID_merged_type)
    {
      // do last one
      auto &merged_type = to_merged_type(*p);
      sub = &merged_type.last_type();
    }

    if(sub->id()==ID_frontend_pointer ||
       sub->id()==ID_array ||
       sub->id()==ID_code)
    {
      // walk down
      p=&sub->add_subtype();
    }
    else
    {
      if(p->id()==ID_abstract)
      {
        p->swap(src);
        break;
      }
      else if(p->is_nil())
        UNREACHABLE;
      else if(p->id().empty())
        UNREACHABLE;
      else
      {
        // *p is now type or symbol

        // save symbol
        typet symbol=*p;
        p->swap(src);

        // find spot where to put symbol
        while(true)
        {
          if(p->id()==ID_abstract)
          {
            p->swap(symbol);
            break;
          }
          else if(p->id()==ID_merged_type)
          {
            auto &merged_type = to_merged_type(*p);
            p=&merged_type.last_type();
          }
          else if(p->id().empty())
            UNREACHABLE;
          else if(p->is_nil())
            UNREACHABLE;
          else
            p=&p->add_subtype();
        }
        break;
      }
    }
  }
}

/*******************************************************************\

Function: make_subtype

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void make_subtype(YYSTYPE dest, YYSTYPE src)
{
  make_subtype(stack_type(dest), stack_type(src));
}

/*******************************************************************\

Function: make_pointer

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void make_pointer(const YYSTYPE dest)
{
  // The below deliberately avoids pointer_type().
  // The width is set during conversion.
  stack_type(dest).id(ID_frontend_pointer);
  stack_type(dest).add_subtype()=typet(ID_abstract);
}

/*******************************************************************\

Function: do_pointer

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void do_pointer(const YYSTYPE ptr, const YYSTYPE dest)
{
  make_pointer(ptr);
  make_subtype(dest, ptr);
}

/*******************************************************************\

Function: create_function_scope

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void create_function_scope(const YYSTYPE d)
{
  ansi_c_declarationt &declaration=to_ansi_c_declaration(parser_stack(d));
  ansi_c_declaratort &declarator=declaration.declarator();

  irep_idt function_name=declarator.get_base_name();

  // record which function we are in
  PARSER.set_function(function_name);

  // new_scope prepends the prefix of the current scope, which is
  // non-empty for a GCC nested function
  PARSER.new_scope(id2string(function_name) + "::");

  // We look at the last type in case of a merged declarator type.
  typet *declarator_type = &declarator.type();
  if(declarator_type->id()==ID_merged_type)
  {
    // we want the last one
    auto &merged_type = to_merged_type(*declarator_type);
    declarator_type = &merged_type.last_type();
  }

  // The grammar doesn't actually enforce that a function type
  // is used to define a function body. We will complain in the
  // type checker about it.
  if(declarator_type->id()==ID_code)
  {
    code_typet &code_type=to_code_type(*declarator_type);

    code_typet::parameterst &parameters=code_type.parameters();

    // Add the parameter declarations to the scope.
    for(auto &param : parameters)
    {
      if(param.id()==ID_declaration)
      {
        ansi_c_declarationt &param_decl=to_ansi_c_declaration(param);

        // we record the function name in the location
        param_decl.add_source_location().set_function(function_name);

        if(!param_decl.declarators().empty())
        {
          // add to scope
          irep_idt base_name=param_decl.declarator().get_base_name();
          ansi_c_identifiert &identifier=
            PARSER.current_scope().name_map[base_name];
          identifier.id_class=ansi_c_id_classt::ANSI_C_SYMBOL;
          identifier.base_name=base_name;
          identifier.prefixed_name=param_decl.declarator().get_name();
        }
      }
    }
  }
}

/*******************************************************************\

Function: adjust_KnR_parameters

  Inputs:

 Outputs:

 Purpose: this patches the KnR parameter types into the
          function type

\*******************************************************************/

static void adjust_KnR_parameters(
  irept &parameters,
  exprt &declarations)
{
  // the below is probably better done in the type checker

  Forall_operands(d_it, declarations)
  {
    DATA_INVARIANT(d_it->id()==ID_declaration, "expected declaration");
    ansi_c_declarationt &declaration=
      to_ansi_c_declaration(static_cast<exprt &>(*d_it));

    // Go over declarators
    ansi_c_declarationt::declaratorst &declarators=
      declaration.declarators();

    for(const auto &decl : declarators)
    {
      irep_idt base_name=decl.get_base_name();

      // we just do a linear search over the parameters
      // this could be improved with a hash map
      for(auto &parameter : parameters.get_sub())
      {
        ansi_c_declarationt &p_decl=
          to_ansi_c_declaration(static_cast<exprt &>(parameter));

        if(p_decl.declarator().get_base_name()==base_name)
        {
          // match
          // This copies the declaration type, which can be a
          // problem if there are compound bodies in there.
          p_decl.type()=declaration.type();
          p_decl.declarator().type()=decl.type();
          break;
        }
      }
    }
  }
}

/*******************************************************************\

Function: new_auto_type_declaration

  Inputs:

 Outputs:

 Purpose: Build a declaration for a GCC `__auto_type` declarator.

   `[<qualifiers>] __auto_type <declarator> <attributes> = <initializer>;`

 is handled as

   `[<qualifiers>] typeof(<initializer>) <declarator> = <initializer>;`

 Shared by the unqualified and qualified `TOK_GCC_AUTO_TYPE` productions
 in parser.y; keep those two productions in sync via this helper.

\*******************************************************************/

static void new_auto_type_declaration(
  YYSTYPE &result,
  YYSTYPE auto_type_node,
  YYSTYPE declarator,
  YYSTYPE attributes,
  YYSTYPE initializer,
  const YYSTYPE *qualifier_list)
{
  // turn the __auto_type node into typeof(initializer)
  parser_stack(auto_type_node).id(ID_typeof);
  parser_stack(auto_type_node).copy_to_operands(parser_stack(initializer));

  // merge any qualifier list (const/volatile/...) into the typeof type
  const YYSTYPE type_node = qualifier_list != nullptr
                              ? merge(*qualifier_list, auto_type_node)
                              : auto_type_node;

  declarator = merge(attributes, declarator);

  // the symbol has to be visible during initialization
  init(result, ID_declaration);
  parser_stack(result).type().swap(parser_stack(type_node));
  PARSER.add_declarator(parser_stack(result), parser_stack(declarator));
  // add the initializer
  to_ansi_c_declaration(parser_stack(result))
    .add_initializer(parser_stack(initializer));
}

/*******************************************************************\

Function: nested_function_definition_head

  Inputs: result - YYSTYPE for the resulting declaration;
          type - YYSTYPE holding the (return) type specifier;
          declarator - YYSTYPE holding the function declarator (with any
            post-declarator attributes already merged in).

 Outputs:

 Purpose: Shared mid-rule action for the alternatives of
          gcc_nested_function_definition. Builds the ansi_c_declaration
          for the nested function head and opens the nested function's
          scope, like function_head does for a top-level function. The
          declaration is marked as a nested function, which makes
          add_declarator put the function into the enclosing block
          scope rather than into the root scope. The enclosing function
          is remembered so that nested_function_definition_body can
          restore it.

\*******************************************************************/

static void nested_function_definition_head(
  YYSTYPE &result,
  YYSTYPE type,
  YYSTYPE declarator)
{
  init(result, ID_declaration);
  parser_stack(result).type().swap(parser_stack(type));
  to_ansi_c_declaration(parser_stack(result)).set_is_nested_function(true);
  PARSER.add_declarator(parser_stack(result), parser_stack(declarator));
  PARSER.enclosing_function_names.push_back(
    PARSER.source_location().get_function());
  create_function_scope(result);
}

/*******************************************************************\

Function: nested_function_definition_body

  Inputs: result - YYSTYPE for the resulting declaration statement;
          declaration - YYSTYPE holding the ansi_c_declaration produced
            by nested_function_definition_head;
          body - YYSTYPE holding the parsed function body.

 Outputs:

 Purpose: Shared post-body action for the alternatives of
          gcc_nested_function_definition. Attaches the body as the
          declaration's initialiser, closes the nested function's scope,
          makes the enclosing function the current function again (so
          that, e.g., `__func__` in the remainder of the enclosing body
          expands to the enclosing function's name), and wraps the
          result as a declaration statement so it fits inside a block.

\*******************************************************************/

static void nested_function_definition_body(
  YYSTYPE &result,
  YYSTYPE declaration,
  YYSTYPE body)
{
  ansi_c_declarationt &ansi_c_declaration =
    to_ansi_c_declaration(parser_stack(declaration));
  DATA_INVARIANT(
    ansi_c_declaration.declarators().size() == 1, "exactly one declarator");
  ansi_c_declaration.add_initializer(parser_stack(body));
  PARSER.pop_scope();

  PRECONDITION(!PARSER.enclosing_function_names.empty());
  if(PARSER.enclosing_function_names.back().empty())
    PARSER.clear_function();
  else
    PARSER.set_function(PARSER.enclosing_function_names.back());
  PARSER.enclosing_function_names.pop_back();

  // Wrap as a declaration statement so it fits in a block.
  init(result);
  statement(result, ID_decl);
  mto(result, declaration);
}
