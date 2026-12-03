/*******************************************************************\

Module: C++ Language Parsing

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/

/// \file
/// C++ Language Parsing

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/cprover_prefix.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>

#include <ansi-c/ansi_c_y.tab.h>
#include <ansi-c/literals/convert_integer_literal.h>
#include <ansi-c/merged_type.h>

#include "cpp_cast_ambiguity.h"
#include "cpp_enum_type.h"
#include "cpp_member_spec.h"
#include "cpp_parser.h"
#include "cpp_token_buffer.h"

#include <algorithm>
#include <cctype>
#include <cstring>
#include <functional>
#include <map>
#include <set>

#ifdef DEBUG
#include <iostream>

static unsigned __indent;

struct indenter // NOLINT(readability/identifiers)
{
  indenter() { __indent+=2; }
  ~indenter() { __indent-=2; }
};

#define TOK_TEXT \
{ \
  cpp_tokent _tk; \
  lex.LookAhead(0, _tk); \
  std::cout << std::string(__indent, ' ') << "Text [" << _tk.line_no << "]: " \
    << _tk.text << '\n'; \
}
#endif

class new_scopet
{
public:
  new_scopet():kind(kindt::NONE), anon_count(0), parent(nullptr)
  {
  }

  enum class kindt
  {
    NONE,
    TEMPLATE,
    MEMBER,
    FUNCTION,
    VARIABLE,
    TYPEDEF,
    TAG,
    NAMESPACE,
    CLASS_TEMPLATE,
    MEMBER_TEMPLATE,
    FUNCTION_TEMPLATE,
    VARIABLE_TEMPLATE,
    BLOCK,
    NON_TYPE_TEMPLATE_PARAMETER,
    TYPE_TEMPLATE_PARAMETER,
    TEMPLATE_TEMPLATE_PARAMETER
  };

  kindt kind;
  irep_idt id;

  bool is_type() const
  {
    return kind==kindt::TYPEDEF ||
           kind==kindt::TYPE_TEMPLATE_PARAMETER ||
           kind==kindt::TAG ||
           kind==kindt::CLASS_TEMPLATE;
  }

  bool is_template() const
  {
    return kind == kindt::FUNCTION_TEMPLATE || kind == kindt::CLASS_TEMPLATE ||
           kind == kindt::MEMBER_TEMPLATE || kind == kindt::VARIABLE_TEMPLATE;
  }

  bool is_named_scope() const
  {
    return kind==kindt::NAMESPACE ||
           kind==kindt::TAG ||
           kind==kindt::TYPE_TEMPLATE_PARAMETER;
  }

  static const char *kind2string(kindt kind)
  {
    switch(kind)
    {
    case kindt::NONE:
      return "?";
    case kindt::TEMPLATE:
      return "TEMPLATE";
    case kindt::MEMBER:
      return "MEMBER";
    case kindt::FUNCTION:
      return "FUNCTION";
    case kindt::VARIABLE:
      return "VARIABLE";
    case kindt::TYPEDEF:
      return "TYPEDEF";
    case kindt::TAG:
      return "TAG";
    case kindt::NAMESPACE:
      return "NAMESPACE";
    case kindt::CLASS_TEMPLATE:
      return "CLASS_TEMPLATE";
    case kindt::MEMBER_TEMPLATE:
      return "MEMBER_TEMPLATE";
    case kindt::FUNCTION_TEMPLATE:
      return "FUNCTION_TEMPLATE";
    case kindt::VARIABLE_TEMPLATE:
      return "VARIABLE_TEMPLATE";
    case kindt::BLOCK:
      return "BLOCK";
    case kindt::NON_TYPE_TEMPLATE_PARAMETER:
      return "NON_TYPE_TEMPLATE_PARAMETER";
    case kindt::TYPE_TEMPLATE_PARAMETER:
      return "TYPE_TEMPLATE_PARAMETER";
    case kindt::TEMPLATE_TEMPLATE_PARAMETER:
      return "TEMPLATE_TEMPLATE_PARAMETER";
    default:
      return "";
    }
  }

  typedef std::map<irep_idt, new_scopet> id_mapt;
  id_mapt id_map;

  std::size_t anon_count;

  new_scopet *parent;

  inline void print(std::ostream &out) const
  {
    print_rec(out, 0);
  }

  irep_idt get_anon_id()
  {
    ++anon_count;
    return "#anon"+std::to_string(anon_count);
  }

  std::string full_name() const
  {
    return (parent==nullptr?"":(parent->full_name()+"::"))+
           id2string(id);
  }

protected:
  void print_rec(std::ostream &, unsigned indent) const;
};

class save_scopet
{
public:
  explicit save_scopet(new_scopet *&_scope):
    scope_ptr(_scope), old_scope(_scope)
  {
  }

  inline ~save_scopet()
  {
    scope_ptr=old_scope;
  }

protected:
  new_scopet *&scope_ptr;
  new_scopet *old_scope;
};

void new_scopet::print_rec(std::ostream &out, unsigned indent) const
{
  for(id_mapt::const_iterator
      it=id_map.begin();
      it!=id_map.end();
      it++)
  {
    out << std::string(indent, ' ') << it->first << ": "
        << kind2string(it->second.kind) << '\n';
    it->second.print_rec(out, indent+2);
  }
}

class Parser // NOLINT(readability/identifiers)
{
public:
  Parser(cpp_parsert &_cpp_parser, message_handlert &message_handler)
    : lex(_cpp_parser.token_buffer),
      parse_tree(_cpp_parser.parse_tree),
      message_handler(message_handler),
      max_errors(10),
      cpp11(config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP11),
      cpp20(config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP20),
      msvc_concepts(
        config.ansi_c.mode == configt::ansi_ct::flavourt::VISUAL_STUDIO)
  {
    root_scope.kind=new_scopet::kindt::NAMESPACE;
    current_scope=&root_scope;
  }

  bool operator()();

protected:
  cpp_token_buffert &lex;
  cpp_parse_treet &parse_tree;
  message_handlert &message_handler;

  /// see rDeclaration
  std::size_t declaration_counter = 0;

  // scopes
  new_scopet root_scope;
  new_scopet *current_scope;
  new_scopet &add_id(const irept &name, new_scopet::kindt);
  new_scopet &add_id(const irep_idt &, new_scopet::kindt);
  void make_sub_scope(const irept &name, new_scopet::kindt);
  void make_sub_scope(const irep_idt &, new_scopet::kindt);
  new_scopet *lookup_id(const irep_idt &id);
  bool in_template_scope() const;

  enum DeclKind { kDeclarator, kArgDeclarator, kCastDeclarator };
  enum TemplateDeclKind { tdk_unknown, tdk_decl, tdk_instantiation,
                          tdk_specialization, num_tdks };

  // rules
  bool rProgram(cpp_itemt &item);

  bool SyntaxError();

  bool rDefinition(cpp_itemt &);
  bool rModuleDeclaration();
  bool rImportDeclaration();
  bool rExportDeclaration(cpp_itemt &);
  bool is_identifier_with_text(unsigned offset, const irep_idt &text);
  bool rNullDeclaration(cpp_declarationt &);
  bool rTypedef(cpp_declarationt &);
  bool rTypedefUsing(cpp_declarationt &);
  std::optional<codet> rTypedefStatement();
  bool rForRangeBindings(cpp_declarationt &);
  bool rTypeSpecifier(typet &, bool);
  bool isTypeSpecifier(unsigned offset = 0);
  bool rLinkageSpec(cpp_linkage_spect &);
  bool rNamespaceSpec(cpp_namespace_spect &);
  bool rUsing(cpp_usingt &);
  bool rUsingOrTypedef(cpp_itemt &);
  bool rStaticAssert(cpp_static_assertt &);
  bool rLinkageBody(cpp_linkage_spect::itemst &);
  bool rTemplateDecl(cpp_declarationt &);
  bool rTemplateDecl2(typet &, TemplateDeclKind &kind);
  bool rTempArgList(irept &);
  bool rTempArgDeclaration(cpp_declarationt &);
  void hoist_template_parameter_pack_ellipsis(cpp_declarationt &);
  bool rExternTemplateDecl(cpp_declarationt &);

  bool rDeclaration(cpp_declarationt &);
  bool rDeclarationBody(cpp_declarationt &);
  bool rIntegralDeclaration(
    cpp_declarationt &,
    cpp_storage_spect &,
    cpp_member_spect &,
    typet &,
    typet &);
  bool rConstDeclaration(cpp_declarationt &);
  bool rOtherDeclaration(
    cpp_declarationt &,
    cpp_storage_spect &,
    cpp_member_spect &,
    typet &);
  bool rCondition(exprt &, int terminator = ')');
  bool rSimpleDeclaration(cpp_declarationt &);

  bool isConstructorDecl();
  bool isPtrToMember(int);
  bool optMemberSpec(cpp_member_spect &);
  bool optStorageSpec(cpp_storage_spect &);
  bool optCvQualify(typet &);
  bool optAlignas(typet &);
  bool optAlignasOne(typet &);
  bool rGCCAttribute(typet &);
  bool optAttribute(typet &);
  bool optIntegralTypeOrClassSpec(typet &);
  bool rConstructorDecl(
    cpp_declaratort &,
    typet &,
    typet &trailing_return_type);
  bool optThrowDecl(irept &);

  bool rDeclarators(cpp_declarationt::declaratorst &, bool, bool=false);
  bool rDeclaratorWithInit(cpp_declaratort &, bool, bool);
  bool rDeclarator(cpp_declaratort &, DeclKind, bool, bool);
  bool rDeclaratorQualifier();
  bool optPtrOperator(typet &);
  bool rMemberInitializers(irept &);
  bool rMemberInit(exprt &);

  bool rName(irept &);
  bool rConstraintLogicalExpr(exprt &);
  static bool starts_declaration_after_requires_clause(int token);
  bool rOperatorName(irept &);
  bool rCastOperatorName(irept &);
  bool rPtrToMember(irept &);
  bool rTemplateArgs(irept &);

  bool rArgDeclListOrInit(exprt &, bool&, bool);
  bool rArgDeclList(irept &);
  bool rArgDeclaration(cpp_declarationt &);

  bool rFunctionArguments(exprt &);
  bool rInitializeExpr(exprt &);
  /// Whether the last braced initializer list that rInitializeExpr parsed
  /// ends with a comma (`{ 1, 2, }')
  bool braced_initializer_list_ends_with_comma = false;
  static void mark_direct_list_init(exprt &);

  bool rEnumSpec(typet &);
  bool rEnumBody(irept &);
  bool rClassSpec(typet &);
  void unwrap_attributed_class_spec(typet &);
  bool rBaseSpecifiers(irept &);
  bool rClassBody(exprt &);
  bool rClassMember(cpp_itemt &);
  bool rAccessDecl(cpp_declarationt &);

  bool rCommaExpression(exprt &);

  bool rExpression(exprt &, bool);
  bool rConditionalExpr(exprt &, bool);
  bool rLogicalOrExpr(exprt &, bool);
  bool rLogicalAndExpr(exprt &, bool);
  bool rInclusiveOrExpr(exprt &, bool);
  bool rExclusiveOrExpr(exprt &, bool);
  bool rAndExpr(exprt &, bool);
  bool rEqualityExpr(exprt &, bool);
  bool rRelationalExpr(exprt &, bool);
  bool rShiftExpr(exprt &, bool);
  bool rAdditiveExpr(exprt &);
  bool rMultiplyExpr(exprt &);
  bool rPmExpr(exprt &);
  bool rCastExpr(exprt &);
  bool rTypeName(typet &);
  bool rTypeNameOrFunctionType(typet &);
  bool rUnaryExpr(exprt &);
  bool rThrowExpr(exprt &);
  bool rNoexceptExpr(exprt &);
  bool rSizeofExpr(exprt &);
  bool rTypeidExpr(exprt &);
  bool rAlignofExpr(exprt &);
  bool isAllocateExpr(int);
  bool rAllocateExpr(exprt &);
  bool rAllocateType(exprt &, typet &, exprt &);
  bool rNewDeclarator(typet &);
  bool rAllocateInitializer(exprt &);
  bool rCppCastExpr(exprt &);
  bool rPostfixExpr(exprt &);
  bool rPrimaryExpr(exprt &);
  bool rLambdaExpr(exprt &);
  unsigned lambda_uid_counter = 0;
  bool rVarName(exprt &);
  bool rVarNameCore(exprt &);
  bool maybeTemplateArgs();

  bool rFunctionBody(cpp_declaratort &);
  bool rContractAttributes(typet &);
  std::optional<codet> rCompoundStatement();
  std::optional<codet> rStatement();
  std::optional<codet> rIfStatement();
  std::optional<codet> rSwitchStatement();
  std::optional<codet> rWhileStatement();
  std::optional<codet> rDoStatement();
  std::optional<codet> rForStatement();
  std::optional<codet> rTryStatement();

  std::optional<codet> rExprStatement();
  std::optional<codet> rDeclarationStatement();
  std::optional<codet>
  rIntegralDeclStatement(cpp_storage_spect &, typet &, typet &);
  std::optional<codet> rOtherDeclStatement(cpp_storage_spect &, typet &);

  bool MaybeTypeNameOrClassTemplate(cpp_tokent &);
  bool nested_declarator_names_a_type(const irept &name);
  bool names_member_of_type_template_parameter(const irept &name);
  /// see cpp_cast_ambiguity.h: whether the type-id of `( type-id )` in
  /// rCastExpr is a name that may not be a type
  enum class cast_type_idt
  {
    TYPE,
    KNOWN_TYPE_NAME,
    NAME,
    NOT_A_TYPE
  };
  cast_type_idt classify_cast_type_id(const typet &);
  bool may_start_template_argument_list(const irept &name);
  bool logical_operator_before_closing_angle();
  /// set by rCastExpr while it parses the operand of an ambiguous cast that
  /// starts with `(`: the parenthesized expression (or cast) parsed next is
  /// the argument list of the call the cast may be
  bool cast_group_pending = false;
  /// set by rOtherDeclStatement for the declarators that follow: the
  /// decl-specifier is a name the parser knows as a type
  bool decl_specifier_is_known_type = false;
  /// ... and that type is a class name (a tag), which a function or
  /// variable of the same name may hide ([basic.lookup.general]/4)
  bool decl_specifier_is_class_name = false;
  void SkipTo(int token);
  bool moreVarName();

  bool rString(cpp_tokent &tk);

  // GCC extensions
  std::optional<codet> rGCCAsmStatement();

  // MSC extensions
  std::optional<codet> rMSC_tryStatement();
  std::optional<codet> rMSC_leaveStatement();
  std::optional<codet> rMSCAsmStatement();
  std::optional<codet> rMSC_if_existsStatement();
  bool rMSC_if_existsInitializer(exprt &, bool &);
  bool rTypePredicate(exprt &);
  bool rMSCuuidof(exprt &);
  bool rMSC_if_existsExpr(exprt &);

  std::size_t number_of_errors;
  irep_idt current_function;
  /// the names in the nested-name-specifiers of the declarator-ids of the
  /// function definitions whose bodies are being parsed, outermost first
  std::vector<irep_idt> definition_qualifier_names;

  void merge_types(const typet &src, typet &dest);
  void apply_pragma_pack(cpp_declarationt &declaration, int pack);

  void set_location(irept &dest, const cpp_tokent &token)
  {
    source_locationt &source_location=
      static_cast<source_locationt &>(dest.add(ID_C_source_location));
    source_location.set_file(token.filename);
    source_location.set_line(token.line_no);
    if(!current_function.empty())
      source_location.set_function(current_function);
    // Propagate #pragma CPROVER annotations
    const irept &pragmas =
      token.data.find(ID_C_source_location).find(ID_pragma);
    if(pragmas.is_not_nil())
      source_location.add(ID_pragma) = pragmas;
  }

  void make_subtype(const typet &src, typet &dest)
  {
    typet *p=&dest;

    while(!p->id().empty() && p->is_not_nil())
    {
      if(p->id()==ID_merged_type)
      {
        auto &merged_type = to_merged_type(*p);
        p = &merged_type.last_type();
      }
      else
        p = &p->add_subtype();
    }

    *p=src;
  }

  unsigned int max_errors;
  const bool cpp11;
  const bool cpp20;
  const bool msvc_concepts;

  // Base names of C++20 concepts seen so far (`template<...> concept Name =
  // ...`).  Used to recognise a *qualified* concept name (e.g.
  // `std::__detail::__dereferenceable`) as a type-constraint on a template
  // parameter ([temp.param]/1), where the leading namespace would otherwise
  // make the parameter look like a non-type parameter.
  std::set<irep_idt> concept_names;
};

/// Marks \p exp as part of the region of an ambiguous cast (see
/// cpp_cast_ambiguity.h) if one of its operands is.
static void mark_cast_ambiguity_region(exprt &exp)
{
  for(const auto &op : exp.operands())
  {
    if(op.get_bool(ID_C_cast_ambiguity()))
    {
      exp.set(ID_C_cast_ambiguity(), true);
      return;
    }
  }
}

static bool is_identifier(int token)
{
  return token == TOK_GCC_IDENTIFIER || token == TOK_MSC_IDENTIFIER;
}

/// Check if the token at the given lookahead offset is an identifier
/// with the given base name.
bool Parser::is_identifier_with_text(unsigned offset, const irep_idt &text)
{
  cpp_tokent tk;
  if(!is_identifier(lex.LookAhead(offset, tk)))
    return false;
  return tk.data.get(ID_C_base_name) == text;
}
new_scopet &Parser::add_id(const irept &cpp_name, new_scopet::kindt kind)
{
  irep_idt id;

  if(cpp_name.get_sub().size()==1 &&
     cpp_name.get_sub().front().id()==ID_name)
    id=cpp_name.get_sub().front().get(ID_identifier);
  else
    id=current_scope->get_anon_id();

  return add_id(id, kind);
}

new_scopet &Parser::add_id(const irep_idt &id, new_scopet::kindt kind)
{
  new_scopet &s=current_scope->id_map[id];

  s.kind=kind;
  s.id=id;
  s.parent=current_scope;

  return s;
}

void Parser::make_sub_scope(const irept &cpp_name, new_scopet::kindt kind)
{
  new_scopet &s=add_id(cpp_name, kind);
  current_scope=&s;
}

void Parser::make_sub_scope(const irep_idt &id, new_scopet::kindt kind)
{
  new_scopet &s=add_id(id, kind);
  current_scope=&s;
}

new_scopet *Parser::lookup_id(const irep_idt &id)
{
  for(new_scopet *scope = current_scope; scope != nullptr;
      scope = scope->parent)
  {
    auto it = scope->id_map.find(id);
    if(it != scope->id_map.end())
      return &(it->second);
  }
  return nullptr;
}

bool Parser::in_template_scope() const
{
  for(new_scopet *scope = current_scope; scope != nullptr;
      scope = scope->parent)
  {
    if(scope->kind == new_scopet::kindt::TEMPLATE)
      return true;
  }
  return false;
}

bool Parser::rString(cpp_tokent &tk)
{
  if(lex.get_token(tk)!=TOK_STRING)
    return false;

  return true;
}

void Parser::merge_types(const typet &src, typet &dest)
{
  if(src.is_nil())
    return;

  if(dest.is_nil())
    dest=src;
  else
  {
    if(dest.id()!=ID_merged_type)
    {
      source_locationt location=dest.source_location();
      merged_typet tmp;
      tmp.move_to_subtypes(dest);
      tmp.add_source_location()=location;
      dest=tmp;
    }

    // the end of the subtypes container needs to stay the same,
    // since several analysis functions traverse via the end for
    // merged_types
    auto &sub = to_type_with_subtypes(dest).subtypes();
    sub.emplace(sub.begin(), src);
  }
}

bool Parser::SyntaxError()
{
#define ERROR_TOKENS 4

  cpp_tokent t[ERROR_TOKENS];

  for(std::size_t i=0; i<ERROR_TOKENS; i++)
    lex.LookAhead(i, t[i]);

  if(t[0].kind!='\0')
  {
    source_locationt source_location;
    source_location.set_file(t[0].filename);
    source_location.set_line(std::to_string(t[0].line_no));

    std::string message = "parse error before '";

    for(std::size_t i=0; i<ERROR_TOKENS; i++)
      if(t[i].kind!='\0')
      {
        if(i!=0)
          message+=' ';
        message+=t[i].text;
      }

    message+="'";

    messaget log{message_handler};
    log.error().source_location = source_location;
    log.error() << message << messaget::eom;
  }

  return ++number_of_errors < max_errors;
}

bool Parser::rProgram(cpp_itemt &item)
{
  while(lex.LookAhead(0)!='\0')
    if(rDefinition(item))
      return true;
    else
    {
      cpp_tokent tk;

      if(!SyntaxError())
        return false;                // too many errors

      SkipTo(';');
      lex.get_token(tk);        // ignore ';'
    }

  return false;
}

/*
  declaration                                         [gram.dcl]
  : block.declaration
  | function.definition
  | template.declaration
  | explicit.instantiation
  | explicit.specialization
  | linkage.specification
  | namespace.definition
  | empty.declaration
  | attribute.declaration

  block.declaration
  : simple.declaration
  | asm.definition
  | namespace.alias.definition
  | using.declaration
  | using.directive
  | static_assert.declaration
  | alias.declaration

  C++11 [dcl.dcl] (A.6)
*/
bool Parser::rDefinition(cpp_itemt &item)
{
  int t=lex.LookAhead(0);

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rDefinition 1 " << t
            << '\n';
#endif

  // C++20 module declarations: module, import, export module/import
  if(cpp20 && is_identifier(t))
  {
    if(is_identifier_with_text(0, "module"))
    {
      if(rModuleDeclaration())
      {
        item.make_declaration();
        return true;
      }
      return false;
    }
    else if(is_identifier_with_text(0, "import"))
    {
      if(rImportDeclaration())
      {
        item.make_declaration();
        return true;
      }
      return false;
    }
    else if(is_identifier_with_text(0, "export"))
    {
      return rExportDeclaration(item);
    }
  }

  if(t==';')
    return rNullDeclaration(item.make_declaration());
  else if(t==TOK_TYPEDEF)
    return rTypedef(item.make_declaration());
  else if(t==TOK_TEMPLATE)
    return rTemplateDecl(item.make_declaration());
  else if(t==TOK_EXTERN && lex.LookAhead(1)==TOK_STRING)
    return rLinkageSpec(item.make_linkage_spec());
  else if(t==TOK_EXTERN && lex.LookAhead(1)==TOK_TEMPLATE)
    return rExternTemplateDecl(item.make_declaration());
  else if(t==TOK_NAMESPACE)
    return rNamespaceSpec(item.make_namespace_spec());
  else if(t==TOK_INLINE && lex.LookAhead(1)==TOK_NAMESPACE)
    return rNamespaceSpec(item.make_namespace_spec());
  else if(t==TOK_USING)
    return rUsingOrTypedef(item);
  else if(t==TOK_STATIC_ASSERT)
    return rStaticAssert(item.make_static_assert());
  else if(t == TOK_GCC_ASM)
  {
    // top-level asm declaration
    auto statement = rGCCAsmStatement();
    if(!statement.has_value())
      return false;
    item.make_declaration();
    return true;
  }
  else
    return rDeclaration(item.make_declaration());
}

// C++20 module-declaration: [export] module module-name [module-partition] ;
// Parsed and ignored — CBMC treats the file as a normal translation unit.
bool Parser::rModuleDeclaration()
{
  cpp_tokent tk;
  lex.get_token(tk); // consume 'module'

  // Skip tokens until ';'
  while(lex.LookAhead(0) != ';' && lex.LookAhead(0) != '\0')
    lex.get_token(tk);

  if(lex.LookAhead(0) == ';')
    lex.get_token(tk);

  return true;
}

// C++20 import-declaration: import module-name ; | import <header> ;
// 'import <header>' is rewritten to #include during preprocessing (future).
// For now, skip with a warning.
bool Parser::rImportDeclaration()
{
  cpp_tokent tk;
  lex.get_token(tk); // consume 'import'

  cpp_tokent import_tk;
  lex.LookAhead(0, import_tk);

  // Skip tokens until ';'
  while(lex.LookAhead(0) != ';' && lex.LookAhead(0) != '\0')
    lex.get_token(tk);

  if(lex.LookAhead(0) == ';')
    lex.get_token(tk);

  {
    messaget log{message_handler};
    log.warning() << "ignoring C++20 import declaration" << messaget::eom;
  }

  return true;
}

// C++20 export-declaration:
//   export module-declaration
//   export import-declaration
//   export declaration
//   export { declaration-seq }
bool Parser::rExportDeclaration(cpp_itemt &item)
{
  cpp_tokent tk;
  lex.get_token(tk); // consume 'export'

  if(is_identifier_with_text(0, "module"))
  {
    if(!rModuleDeclaration())
      return false;
    item.make_declaration();
    return true;
  }
  else if(is_identifier_with_text(0, "import"))
  {
    if(!rImportDeclaration())
      return false;
    item.make_declaration();
    return true;
  }
  else if(lex.LookAhead(0) == '{')
  {
    // export { declaration-seq }
    // Parse each declaration and add directly to the parse tree.
    lex.get_token(tk); // consume '{'
    while(lex.LookAhead(0) != '}' && lex.LookAhead(0) != '\0')
    {
      cpp_itemt block_item;
      if(!rDefinition(block_item))
      {
        if(!SyntaxError())
          return false;
        SkipTo('}');
        break;
      }
      parse_tree.items.push_back(block_item);
    }
    if(lex.LookAhead(0) == '}')
      lex.get_token(tk);
    item.make_declaration();
    return true;
  }
  else
  {
    // export declaration — parse the declaration normally
    return rDefinition(item);
  }
}

bool Parser::rNullDeclaration(cpp_declarationt &decl)
{
  cpp_tokent tk;

  if(lex.get_token(tk)!=';')
    return false;

  set_location(decl, tk);

  return true;
}

/*
  typedef.declaration                                 [dcl.typedef]
  : TYPEDEF type.specifier declarators ';'

  C++11 [dcl.typedef] (A.6)
*/
bool Parser::rTypedef(cpp_declarationt &declaration)
{
  cpp_tokent tk;

  if(lex.get_token(tk)!=TOK_TYPEDEF)
    return false;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rTypedef 1\n";
#endif

  declaration=cpp_declarationt();
  set_location(declaration, tk);
  declaration.set_is_typedef();

  if(!rTypeSpecifier(declaration.type(), true))
    return false;

  if(!rDeclarators(declaration.declarators(), true))
  {
    // Redundant typedef: 'typedef __float128 _Float128;' where
    // _Float128 is already a built-in type keyword. The declarator
    // parse fails because the scanner returns a type token instead
    // of an identifier. Skip to the next ';'.
    while(lex.LookAhead(0) != ';' && lex.LookAhead(0) != 0)
      lex.get_token(tk);
    if(lex.LookAhead(0) == ';')
      lex.get_token(tk);
    return true;
  }

  for(const auto &declarator : declaration.declarators())
  {
    if(!declarator.name().is_nil())
      add_id(declarator.name(), new_scopet::kindt::TYPEDEF);
  }

  return true;
}

/*
  alias.declaration                                   [dcl.typedef]
  : USING identifier attribute.specifier.seq? '=' type.id ';'

  C++11 [dcl.typedef] (A.6)
*/
bool Parser::rTypedefUsing(cpp_declarationt &declaration)
{
  cpp_tokent tk;
  typet type_name;

  if(lex.get_token(tk)!=TOK_USING)
    return false;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rTypedefUsing 1\n";
#endif

  declaration=cpp_declarationt();
  set_location(declaration, tk);

  declaration.set_is_typedef();
  declaration.type()=typet(ID_typedef);
  // an alias-declaration, as opposed to a typedef: GCC ignores a GNU type
  // attribute on a class type here (see cpp_typecheckt::typecheck_type)
  declaration.set("#alias_declaration", true);

  if(!is_identifier(lex.get_token(tk)))
    return false;

  cpp_declaratort name;
  name.name()=cpp_namet(tk.data.get(ID_C_base_name));
  name.type().make_nil();

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rTypedefUsing 2\n";
#endif

  if(!optAttribute(declaration.type()))
    return false;

  if(lex.get_token(tk)!='=')
    return false;

  if(!rTypeNameOrFunctionType(type_name))
    return false;

  merge_types(type_name, declaration.type());

  declaration.declarators().push_back(name);

  if(lex.get_token(tk)!=';')
    return false;

  // Register typedef name in the scope
  if(!name.name().is_nil())
    add_id(name.name(), new_scopet::kindt::TYPEDEF);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rTypedefUsing 3\n";
#endif

  return true;
}

std::optional<codet> Parser::rTypedefStatement()
{
  cpp_declarationt declaration;
  if(!rTypedef(declaration))
    return {};

  return code_frontend_declt(
    static_cast<symbol_exprt &>(static_cast<exprt &>(declaration)));
}

/*
  type.specifier                                      [dcl.type]
  : {cv.qualifier} (simple.type.specifier | class.specifier
    | enum.specifier) {cv.qualifier}

  simple.type.specifier                               [dcl.type.simple]
  : nested.name.specifier? type.name
  | nested.name.specifier TEMPLATE simple.template.id
  | CHAR | CHAR16_T | CHAR32_T | WCHAR_T | BOOL | SHORT | INT | LONG
  | SIGNED | UNSIGNED | FLOAT | DOUBLE | VOID | AUTO
  | decltype.specifier

  C++11 [dcl.type] (A.6)
*/
bool Parser::rTypeSpecifier(typet &tspec, bool check)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rTypeSpecifier 0\n";
#endif

  typet cv_q;

  cv_q.make_nil();

  if(!optCvQualify(cv_q))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rTypeSpecifier 0.1\n";
#endif

  if(!optIntegralTypeOrClassSpec(tspec))
    return false;

  if(tspec.is_nil())
  {
    cpp_tokent tk;
    lex.LookAhead(0, tk);

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rTypeSpecifier 1\n";
#endif

    if(check)
      if(!MaybeTypeNameOrClassTemplate(tk))
        return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rTypeSpecifier 2\n";
#endif

    if(!rName(tspec))
      return false;

    // C++20 constrained auto: ConceptName auto
    // Drop the concept constraint and use auto for verification.
    if(lex.LookAhead(0) == TOK_AUTO)
    {
      cpp_tokent auto_tk;
      lex.get_token(auto_tk);
      tspec = typet(ID_auto);
      set_location(tspec, auto_tk);
    }
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rTypeSpecifier 3\n";
#endif

  if(!optCvQualify(cv_q))
    return false;

  merge_types(cv_q, tspec);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rTypeSpecifier 4\n";
#endif

  return true;
}

// isTypeSpecifier() returns true if the next is probably a type specifier.

bool Parser::isTypeSpecifier(unsigned offset)
{
  int t = lex.LookAhead(offset);

  return is_identifier(t) || t == TOK_SCOPE || t == TOK_CONST ||
         t == TOK_VOLATILE || t == TOK_RESTRICT || t == TOK_CHAR ||
         t == TOK_INT || t == TOK_SHORT || t == TOK_LONG || t == TOK_CHAR16_T ||
         t == TOK_CHAR32_T || t == TOK_CHAR8_T || t == TOK_WCHAR_T ||
         t == TOK_COMPLEX // new !!!
         || t == TOK_SIGNED || t == TOK_UNSIGNED || t == TOK_FLOAT ||
         t == TOK_DOUBLE || t == TOK_INT8 || t == TOK_INT16 || t == TOK_INT32 ||
         t == TOK_INT64 || t == TOK_GCC_INT128 || t == TOK_PTR32 ||
         t == TOK_PTR64 || t == TOK_GCC_FLOAT16 || t == TOK_GCC_FLOAT80 ||
         t == TOK_GCC_FLOAT128 || t == TOK_GCC_FLOAT32 ||
         t == TOK_GCC_FLOAT32X || t == TOK_GCC_FLOAT64 ||
         t == TOK_GCC_FLOAT64X || t == TOK_VOID || t == TOK_BOOL ||
         t == TOK_CPROVER_BOOL || t == TOK_CLASS || t == TOK_STRUCT ||
         t == TOK_UNION || t == TOK_ENUM || t == TOK_INTERFACE ||
         t == TOK_TYPENAME || t == TOK_TYPEOF || t == TOK_DECLTYPE ||
         t == TOK_UNDERLYING_TYPE || t == TOK_GCC_BUILTIN_REMOVE_CV ||
         t == TOK_GCC_BUILTIN_REMOVE_CONST ||
         t == TOK_GCC_BUILTIN_REMOVE_VOLATILE ||
         t == TOK_GCC_BUILTIN_REMOVE_REFERENCE ||
         t == TOK_GCC_BUILTIN_REMOVE_CVREF ||
         t == TOK_GCC_BUILTIN_REMOVE_POINTER ||
         t == TOK_GCC_BUILTIN_REMOVE_EXTENT ||
         t == TOK_GCC_BUILTIN_REMOVE_ALL_EXTENTS ||
         t == TOK_GCC_BUILTIN_ADD_LVALUE_REFERENCE ||
         t == TOK_GCC_BUILTIN_ADD_RVALUE_REFERENCE ||
         t == TOK_GCC_BUILTIN_ADD_POINTER || t == TOK_ATOMIC_TYPE_SPECIFIER ||
         (is_identifier(t) && lex.LookAhead(offset + 1) == '(' &&
          is_identifier_with_text(offset, "__decay"));
}

/*
  linkage.specification                               [dcl.link]
  : EXTERN string.literal declaration
  | EXTERN string.literal '{' declaration.seq? '}'

  C++11 [dcl.link] (A.6)
*/
bool Parser::rLinkageSpec(cpp_linkage_spect &linkage_spec)
{
  cpp_tokent tk1, tk2;

  if(lex.get_token(tk1)!=TOK_EXTERN)
    return false;

  if(!rString(tk2))
    return false;

  linkage_spec=cpp_linkage_spect();
  set_location(linkage_spec, tk1);
  linkage_spec.linkage().swap(tk2.data);
  set_location(linkage_spec.linkage(), tk2);

  if(lex.LookAhead(0)=='{')
  {
    if(!rLinkageBody(linkage_spec.items()))
      return false;
  }
  else
  {
    cpp_itemt item;

    if(!rDefinition(item))
      return false;

    linkage_spec.items().push_back(item);
  }

  return true;
}

/*
  namespace.definition                                [namespace.def]
  : INLINE? NAMESPACE identifier? '{' namespace.body '}'
  | NAMESPACE identifier '=' qualified.namespace.specifier ';'

  C++11 [namespace.def] (A.6)
*/

bool Parser::rNamespaceSpec(cpp_namespace_spect &namespace_spec)
{
  cpp_tokent tk1, tk2;
  bool is_inline=false;

  if(lex.LookAhead(0)==TOK_INLINE)
  {
    lex.get_token(tk1);
    is_inline=true;
  }

  if(lex.get_token(tk1)!=TOK_NAMESPACE)
    return false;

  irep_idt name;

  // Tolerate __attribute__ before the namespace name, as used by libc++:
  // namespace __attribute__((__type_visibility__("default"))) std { }
  typet discard;
  if(!optAttribute(discard))
    return false;

  // namespace might be anonymous
  if(lex.LookAhead(0) != '{')
  {
    if(is_identifier(lex.get_token(tk2)))
      name=tk2.data.get(ID_C_base_name);
    else
      return false;
  }

  namespace_spec=cpp_namespace_spect();
  set_location(namespace_spec, tk1);
  namespace_spec.set_namespace(name);
  namespace_spec.set_is_inline(is_inline);

  // C++17: nested namespace definition (namespace A::B::C { })
  // Build nested namespace_spec nodes for each component.
  if(lex.LookAhead(0) == TOK_SCOPE)
  {
    // Parse the rest of the nested name
    std::vector<irep_idt> names;
    names.push_back(name);
    while(lex.LookAhead(0) == TOK_SCOPE)
    {
      lex.get_token(tk2); // eat ::

      // Check for inline nested namespace (C++20, but tolerate)
      if(lex.LookAhead(0) == TOK_INLINE)
        lex.get_token(tk2);

      if(!is_identifier(lex.LookAhead(0)))
        return false;
      lex.get_token(tk2);
      names.push_back(tk2.data.get(ID_C_base_name));
    }

    // Build nested structure from inside out
    // namespace A::B::C { body } becomes
    // namespace A { namespace B { namespace C { body } } }
    cpp_namespace_spect *current = &namespace_spec;
    for(std::size_t i = 1; i < names.size(); i++)
    {
      current->items().push_back(cpp_itemt());
      cpp_namespace_spect &inner =
        current->items().back().make_namespace_spec();
      inner = cpp_namespace_spect();
      set_location(inner, tk1);
      inner.set_namespace(names[i]);
      current = &inner;
    }

    if(lex.LookAhead(0) != '{')
      return false;
    return rLinkageBody(current->items());
  }

  // Tolerate __attribute__ after the namespace name, as used by glibc:
  // inline namespace __cxx11 __attribute__((__abi_tag__ ("cxx11"))) { }
  if(!optAttribute(discard))
    return false;

  switch(lex.LookAhead(0))
  {
  case '{':
    return rLinkageBody(namespace_spec.items());

  case '=': // namespace alias
    lex.get_token(tk2); // eat =
    return rName(namespace_spec.alias());

  default:
    namespace_spec.items().push_back(cpp_itemt());
    return rDefinition(namespace_spec.items().back());
  }
}

/*
  using.declaration                                   [namespace.udecl]
  : USING TYPENAME? nested.name.specifier unqualified.id ';'
  | USING '::' unqualified.id ';'

  using.directive                                     [namespace.udir]
  : attribute.specifier.seq? USING NAMESPACE nested.name.specifier?
    namespace.name ';'

  C++11 [namespace.udecl], [namespace.udir] (A.6)
*/
bool Parser::rUsing(cpp_usingt &cpp_using)
{
  cpp_tokent tk;

  if(lex.get_token(tk)!=TOK_USING)
    return false;

  cpp_using=cpp_usingt();
  set_location(cpp_using, tk);

  if(lex.LookAhead(0)==TOK_NAMESPACE)
  {
    lex.get_token(tk);
    cpp_using.set_namespace(true);
  }

  // C++20 using enum: parse and treat as no-op for now
  if(lex.LookAhead(0) == TOK_ENUM)
  {
    lex.get_token(tk);
    if(!rName(cpp_using.name()))
      return false;
    if(lex.get_token(tk) != ';')
      return false;
    return true;
  }

  if(!rName(cpp_using.name()))
    return false;

  // N5008 [namespace.udecl]/1: `using B<I, T>::f...;` -- a pack expansion
  // over a using-declarator; recorded for the class-template instantiation
  // to expand ([temp.variadic]/6.2)
  if(lex.LookAhead(0) == TOK_ELLIPSIS)
  {
    lex.get_token(tk);
    cpp_using.set(ID_ellipsis, true);
  }

  // Clang's __attribute__((using_if_exists)): a using-declaration naming
  // an entity that does not exist is ignored (libc++'s C library
  // wrappers); record it for the type checker
  typet attributes;
  if(!optAttribute(attributes))
    return false;
  std::function<bool(const typet &)> has_using_if_exists =
    [&has_using_if_exists](const typet &a)
  {
    if(a.id() == "using_if_exists")
      return true;
    if(a.id() == ID_merged_type)
    {
      for(const auto &sub : to_type_with_subtypes(a).subtypes())
        if(has_using_if_exists(sub))
          return true;
    }
    return false;
  };
  if(has_using_if_exists(attributes))
    cpp_using.set("using_if_exists", true);

  if(lex.get_token(tk)!=';')
    return false;

  return true;
}

/*
  alias.declaration | using.declaration               [dcl.typedef]
  : USING identifier attribute.specifier.seq? '=' type.id ';'
  | using.declaration

  C++11 [dcl.typedef], [namespace.udecl] (A.6)
*/
bool Parser::rUsingOrTypedef(cpp_itemt &item)
{
  cpp_token_buffert::post pos = lex.Save();

  cpp_tokent tk;
  if(lex.get_token(tk) != TOK_USING)
    return false;

  typet discard;
  if(
    is_identifier(lex.get_token(tk)) && optAttribute(discard) &&
    lex.LookAhead(0) == '=')
  {
    lex.Restore(pos);
    return rTypedefUsing(item.make_declaration());
  }

  lex.Restore(pos);
  return rUsing(item.make_using());
}

/*
  static_assert.declaration                           [dcl.pre]
  : STATIC_ASSERT '(' constant.expression ',' string.literal ')' ';'

  C++11 [dcl.dcl] (A.6)
*/
bool Parser::rStaticAssert(cpp_static_assertt &cpp_static_assert)
{
  cpp_tokent tk;

  if(lex.get_token(tk)!=TOK_STATIC_ASSERT)
    return false;

  if(lex.get_token(tk)!='(')
    return false;

  exprt cond;

  if(!rExpression(cond, false))
    return false;

  exprt description;

  // C++17: message is optional
  if(lex.LookAhead(0) == ',')
  {
    lex.get_token(tk);
    if(!rExpression(description, false))
      return false;
  }
  else
  {
    description = exprt(ID_string_constant);
    description.set(ID_value, "");
  }

  if(lex.get_token(tk)!=')')
    return false;

  if(lex.get_token(tk)!=';')
    return false;

  cpp_static_assert =
    cpp_static_assertt(std::move(cond), std::move(description));
  set_location(cpp_static_assert, tk);

  return true;
}

/*
  linkage.body : '{' declaration.seq? '}'             [dcl.link]

  Also used for namespace.body.

  C++11 [dcl.link] (A.6)
*/
bool Parser::rLinkageBody(cpp_linkage_spect::itemst &items)
{
  cpp_tokent op, cp;

  if(lex.get_token(op)!='{')
    return false;

  items.clear();
  while(lex.LookAhead(0)!='}')
  {
    if(lex.LookAhead(0) == '\0')
      return false;

    cpp_itemt item;

    if(!rDefinition(item))
    {
      if(!SyntaxError())
        return false;                // too many errors

      SkipTo('}');
      lex.get_token(cp);
      items.push_back(item);
      return true;                // error recovery
    }

    items.push_back(item);
  }

  lex.get_token(cp);
  return true;
}

/*
  template.declaration                                [temp]
  : TEMPLATE '<' template.parameter.list '>' declaration
  | TEMPLATE declaration                              (explicit instantiation)
  | TEMPLATE '<' '>' declaration                      (explicit specialization)

  C++11 [temp.pre] (A.12)

  Parses template-declaration, including template-head (template
  parameter list) and the declaration body.  Also handles
  explicit-specialization (template<>) per [temp.expl.spec].
*/
bool Parser::rTemplateDecl(cpp_declarationt &decl)
{
  TemplateDeclKind kind=tdk_unknown;

  new_scopet *outer_scope = current_scope;

  make_sub_scope("#template", new_scopet::kindt::TEMPLATE);
  current_scope->id_map.clear();

  typet template_type;
  if(!rTemplateDecl2(template_type, kind))
    return false;

  cpp_declarationt body;
  if(lex.LookAhead(0)==TOK_USING)
  {
    if(!rTypedefUsing(body))
      return false;
  }
  else if(lex.LookAhead(0) == TOK_CONCEPT)
  {
    // C++20 concept: template<...> concept Name = expr;
    // Parse as constexpr bool variable for verification purposes.
    cpp_tokent concept_tk;
    lex.get_token(concept_tk);

    cpp_tokent name_tk;
    if(!is_identifier(lex.get_token(name_tk)))
      return false;

    // Remember the concept's base name so a later *qualified* use as a
    // type-constraint (`ns::Name auto`/`template<ns::Name T>`) is recognised
    // ([temp.param]/1).
    concept_names.insert(name_tk.data.get(ID_C_base_name));

    if(lex.get_token(concept_tk) != '=')
      return false;

    exprt constraint;
    if(!rExpression(constraint, false))
      return false;

    if(lex.get_token(concept_tk) != ';')
      return false;

    // Build as: constexpr bool Name = expr;
    body.type() = typet(ID_bool);
    body.storage_spec().set_constexpr();
    cpp_declaratort declarator;
    declarator.name() = cpp_namet(name_tk.data.get(ID_C_base_name));
    set_location(declarator.name(), name_tk);
    declarator.value() = constraint;
    // Marker for the typechecker: failures while evaluating this
    // initializer are CONSTRAINT UNSATISFACTION, not errors
    // (N5008 [temp.constr.atomic]/3).
    declarator.set("#concept", true);
    body.declarators().push_back(declarator);
  }
  else
  {
    // [temp.constr.decl]/1: a requires-clause associates a
    // constraint-expression with a declaration.
    // [temp.pre]/1: template-head may include a requires-clause.
    if(lex.LookAhead(0) == TOK_REQUIRES)
    {
      cpp_tokent req_tk;
      lex.get_token(req_tk);

      // First try the restricted [temp.pre] constraint grammar, which
      // handles multi-argument concept-ids (`requires same_as<T,
      // int>`) that the general expression parser reads as
      // less-than chains.
      //
      // N5008 [temp.pre]/1 + [temp.constr.decl]: a constraint-expression's
      // primary expressions are id-expressions (a concept-id is complete
      // at its closing `>'), literals, or parenthesised expressions; the
      // restricted parser therefore stops exactly where the declaration
      // begins, so ANY identifier may follow -- including the type name
      // of `requires Integral<T> T identity(T a)', where the declared
      // name follows the type name.  (The `identifier identifier'
      // exclusion below guards the GENERAL expression path only, which
      // may read `C<T> T' as a less-than chain.)
      {
        auto saved_pos = lex.Save();
        exprt requires_expr;
        if(rConstraintLogicalExpr(requires_expr))
        {
          if(starts_declaration_after_requires_clause(lex.LookAhead(0)))
          {
            template_type.add(ID_C_requires_clause).swap(requires_expr);
            goto requires_done;
          }
        }
        lex.Restore(saved_pos);
      }

      // Try to parse the requires clause as an expression.
      // Only accept if the next token after the expression is
      // a valid start of a declaration (not consumed by the expr).
      {
        auto saved_pos = lex.Save();
        exprt requires_expr;
        if(rConditionalExpr(requires_expr, false))
        {
          int next = lex.LookAhead(0);
          // Valid tokens after requires clause: type keywords,
          // identifiers (type names), template, using, struct, etc.  An
          // `identifier identifier' sequence is excluded: this general
          // expression path may have read `C<T> T' as a less-than chain.
          if(
            (starts_declaration_after_requires_clause(next) &&
             !is_identifier(next)) ||
            (is_identifier(next) && !is_identifier(lex.LookAhead(1))))
          {
            template_type.add(ID_C_requires_clause).swap(requires_expr);
            goto requires_done;
          }
        }
        lex.Restore(saved_pos);
      }

      // Fallback: skip but count constraints
      std::size_t constraint_count = 1;
      for(;;)
      {
        if(lex.LookAhead(0) == '!')
          lex.get_token(req_tk);
        if(lex.LookAhead(0) == '(')
        {
          // Parenthesized sub-expression: depth-count
          lex.get_token(req_tk);
          int depth = 1;
          while(depth > 0)
          {
            int t = lex.get_token(req_tk);
            if(t == '(')
              ++depth;
            else if(t == ')')
              --depth;
            else if(t == 0)
              return false;
          }
        }
        else if(lex.LookAhead(0) == TOK_REQUIRES)
        {
          // requires-expression: requires(...) { ... }
          lex.get_token(req_tk);
          if(lex.LookAhead(0) == '(')
          {
            lex.get_token(req_tk);
            int depth = 1;
            while(depth > 0)
            {
              int t = lex.get_token(req_tk);
              if(t == '(')
                ++depth;
              else if(t == ')')
                --depth;
              else if(t == 0)
                return false;
            }
          }
          if(lex.LookAhead(0) == '{')
          {
            lex.get_token(req_tk);
            int depth = 1;
            while(depth > 0)
            {
              int t = lex.get_token(req_tk);
              if(t == '{')
                ++depth;
              else if(t == '}')
                --depth;
              else if(t == 0)
                return false;
            }
          }
        }
        else
        {
          if(is_identifier(lex.LookAhead(0)))
          {
            irept discard;
            if(!rName(discard))
              return false;
          }
          else
          {
            // Built-in type trait or other keyword (e.g.,
            // __is_trivially_copyable(T)): consume token and args
            lex.get_token(req_tk);
            if(lex.LookAhead(0) == '(')
            {
              lex.get_token(req_tk);
              int depth = 1;
              while(depth > 0)
              {
                int t = lex.get_token(req_tk);
                if(t == '(')
                  ++depth;
                else if(t == ')')
                  --depth;
                else if(t == 0)
                  return false;
              }
            }
          }
        }
        if(lex.LookAhead(0) == TOK_ANDAND || lex.LookAhead(0) == TOK_OROR)
        {
          if(lex.LookAhead(0) == TOK_ANDAND)
            ++constraint_count;
          lex.get_token(req_tk);
        }
        else
          break;
      }
      // Store constraint count for specialization ordering
      template_type.set(ID_C_requires_clause, std::to_string(constraint_count));
    }
  requires_done:
  {
  }

    if(lex.LookAhead(0) == TOK_USING)
    {
      if(!rTypedefUsing(body))
        return false;
    }
    else if(lex.LookAhead(0) == TOK_TEMPLATE)
    {
      // Nested template after requires clause:
      // template<...> requires ... template<...> class X::Y { ... };
      if(!rTemplateDecl(body))
        return false;
      // Merge the nested template parameters into this template-head, as
      // rTemplateDecl2 does for `template<T> template<U>' without a
      // requires-clause (otherwise the outer head replaces the inner one
      // below and its parameters, e.g. `Const' of an out-of-class member
      // class template of a constrained class template, are unknown).
      // N5008 [temp.constr.decl]/3: the associated constraints are the
      // conjunction of both requires-clauses.
      if(body.get_bool(ID_is_template))
      {
        typet inner_type =
          static_cast<const typet &>(body.find(ID_template_type));
        body.remove(ID_template_type);
        body.remove(ID_is_template);
        auto &params = template_type.add(ID_template_parameters).get_sub();
        for(const auto &p : inner_type.find(ID_template_parameters).get_sub())
          params.push_back(p);
        const irept &inner_req = inner_type.find(ID_C_requires_clause);
        if(inner_req.is_not_nil())
        {
          const irept &outer_req = template_type.find(ID_C_requires_clause);
          // the fallback representation is a constraint count
          const auto is_count = [](const irept &r)
          {
            const std::string &id = id2string(r.id());
            return !id.empty() &&
                   id.find_first_not_of("0123456789") == std::string::npos;
          };
          if(outer_req.is_nil())
            template_type.add(ID_C_requires_clause) = inner_req;
          else if(!is_count(outer_req) && !is_count(inner_req))
          {
            exprt conjunction{ID_and};
            conjunction.add_to_operands(
              exprt{static_cast<const exprt &>(outer_req)},
              exprt{static_cast<const exprt &>(inner_req)});
            template_type.add(ID_C_requires_clause) = conjunction;
          }
        }
      }
    }
    else if(!rDeclaration(body))
      return false;
  }

  // Repackage the decl and body depending upon what kind of template
  // declaration was observed.
  switch(kind)
  {
  case tdk_decl:
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "BODY: " << body.pretty()
              << '\n';
    std::cout << std::string(__indent, ' ')
              << "TEMPLATE_TYPE: " << template_type.pretty() << '\n';
#endif
    body.add(ID_template_type).swap(template_type);
    body.set(ID_is_template, true);
    decl.swap(body);
    break;

  case tdk_instantiation:
    // Repackage the decl; N5008 [temp.explicit]: `template decl;' is an
    // explicit instantiation, which the typechecker instantiates rather
    // than declares.
    decl = body;
    decl.set("#explicit_instantiation", true);
    break;

  case tdk_specialization:
    body.add(ID_template_type).swap(template_type);
    body.set(ID_is_template, true);
    decl.swap(body);
    break;

  case num_tdks:
  case tdk_unknown:
    UNREACHABLE;
    break;
  }

  // Register variable template names so the parser can disambiguate
  // name<args> as template arguments rather than less-than comparison.
  // Skip class templates, function templates, and qualified names
  // (out-of-class static member definitions).
  if(
    (kind == tdk_decl || kind == tdk_specialization) &&
    !decl.is_class_template() && !decl.declarators().empty() &&
    decl.declarators().front().type().id() != ID_function_type &&
    !decl.declarators().front().name().is_qualified())
  {
    const auto &dname = decl.declarators().front().name();
    irep_idt base = dname.get_base_name();
    if(
      base != irep_idt() && lookup_id(base) == nullptr &&
      current_scope->parent != nullptr)
    {
      auto &entry = current_scope->parent->id_map[base];
      entry.kind = new_scopet::kindt::VARIABLE_TEMPLATE;
    }
  }

  // Restore scope to before the template parameter scope so that
  // template parameter names (e.g., _Align from aligned_storage)
  // don't leak into subsequent declarations.  Copy non-parameter
  // names (class/function templates, tags) to the outer scope so
  // they remain visible.
  {
    new_scopet *template_scope = current_scope;
    current_scope = outer_scope;
    for(auto &entry : template_scope->id_map)
    {
      if(
        entry.second.kind != new_scopet::kindt::NON_TYPE_TEMPLATE_PARAMETER &&
        entry.second.kind != new_scopet::kindt::TYPE_TEMPLATE_PARAMETER &&
        entry.second.kind != new_scopet::kindt::TEMPLATE_TEMPLATE_PARAMETER &&
        entry.second.kind != new_scopet::kindt::TEMPLATE)
      {
        outer_scope->id_map.insert(entry);
      }
    }
  }

  return true;
}

bool Parser::rTemplateDecl2(typet &decl, TemplateDeclKind &kind)
{
  cpp_tokent tk;

  if(lex.get_token(tk) != TOK_TEMPLATE)
    return false;

  decl = typet(ID_template);
  set_location(decl, tk);

  if(lex.LookAhead(0) != '<')
  {
    // template instantiation
    kind = tdk_instantiation;
    return true; // ignore TEMPLATE
  }

  if(lex.get_token(tk) != '<')
    return false;

  irept &template_parameters = decl.add(ID_template_parameters);

  if(!rTempArgList(template_parameters))
    return false;

  if(lex.get_token(tk) != '>')
    return false;

  // merge nested template parameters (e.g., template<T> template<U>)
  while(lex.LookAhead(0) == TOK_TEMPLATE)
  {
    lex.get_token(tk);
    if(lex.LookAhead(0) != '<')
      break;

    lex.get_token(tk);
    irept inner_args;
    if(!rTempArgList(inner_args))
      return false;

    if(lex.get_token(tk) != '>')
      return false;

    for(auto &sub : inner_args.get_sub())
      template_parameters.get_sub().push_back(sub);
  }

  if(template_parameters.get_sub().empty())
    // template < > declaration
    kind = tdk_specialization;
  else
    // template < ... > declaration
    kind = tdk_decl;

  return true;
}

/*
  template.parameter.list                             [temp.param]
  : template.parameter
  | template.parameter.list ',' template.parameter

  C++11 [temp.param] (A.12)
*/
bool Parser::rTempArgList(irept &args)
{
  if(lex.LookAhead(0)=='>')
    return true;

  cpp_declarationt a;
  if(!rTempArgDeclaration(a))
    return false;

  args.get_sub().push_back(get_nil_irep());
  args.get_sub().back().swap(a);

  while(lex.LookAhead(0)==',')
  {
    cpp_tokent tk;

    lex.get_token(tk);
    if(!rTempArgDeclaration(a))
      return false;

    args.get_sub().push_back(get_nil_irep());
    args.get_sub().back().swap(a);
  }

  return true;
}

/*
  template.parameter                                  [temp.param]
  : type.parameter
  | parameter.declaration

  type.parameter
  : CLASS '...'? identifier?
  | CLASS identifier? '=' type.id
  | TYPENAME '...'? identifier?
  | TYPENAME identifier? '=' type.id
  | TEMPLATE '<' template.parameter.list '>' CLASS '...'? identifier?
  | TEMPLATE '<' template.parameter.list '>' CLASS identifier? '=' id.expression

  C++11 [temp.param] (A.12)
*/
/// N5008 [temp.param]/5: in a non-type template parameter `int *...P` or
/// `int &...` the ellipsis makes the parameter a template parameter pack.
/// rDeclarator attaches an ellipsis that follows a ptr-operator to that
/// pointer or reference type (the form of a function parameter's pack
/// expansion pattern); move it to the declarator, where a pack is recorded
/// (as for `int ...P`).
void Parser::hoist_template_parameter_pack_ellipsis(
  cpp_declarationt &declaration)
{
  if(declaration.declarators().size() != 1)
    return;
  cpp_declaratort &declarator = declaration.declarators().front();
  if(declarator.get_has_ellipsis())
    return;
  // N5008 [temp.param]/1, [dcl.fct]/23: in `N::T... I' the ellipsis
  // belongs to the declarator-id; the declarator parser recorded it on the
  // (non-pointer) declarator type or on the declaration's type
  if(declarator.type().get_bool(ID_ellipsis))
  {
    declarator.type().remove(ID_ellipsis);
    declarator.set_has_ellipsis();
    return;
  }
  if(declaration.type().get_bool(ID_ellipsis))
  {
    declaration.type().remove(ID_ellipsis);
    declarator.set_has_ellipsis();
    return;
  }
  for(typet *t = &declarator.type(); t->id() == ID_frontend_pointer;
      t = &t->add_subtype())
  {
    if(t->get_bool(ID_ellipsis))
    {
      t->remove(ID_ellipsis);
      declarator.set_has_ellipsis();
      return;
    }
  }
}

bool Parser::rTempArgDeclaration(cpp_declarationt &declaration)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rTempArgDeclaration 0\n";
#endif

  int t0=lex.LookAhead(0);

  // C++20: concept-constrained parameter, e.g. template<Integral T>
  // Treat as typename T (ignore the constraint for verification).
  // Only match if the first identifier is NOT a known template parameter
  // (to avoid misinterpreting template<typename Ty, Ty V>).
  // When followed by ::, try non-type parameter parsing first (for
  // qualified types like std::size_t), falling back to concept path.
  // N5008 [temp.param]/1, [expr.prim.id.qual]: the nested-name-specifier
  // of a type-constraint may start with `::' (the MSVC STL's
  // `template <::std::ranges::contiguous_range _Rng>')
  const bool leading_scope = (cpp20 || msvc_concepts) && t0 == TOK_SCOPE &&
                             is_identifier(lex.LookAhead(1)) &&
                             lex.LookAhead(2) == TOK_SCOPE;
  if(
    leading_scope ||
    ((cpp20 || msvc_concepts) && is_identifier(t0) &&
     (is_identifier(lex.LookAhead(1)) || lex.LookAhead(1) == TOK_ELLIPSIS ||
      lex.LookAhead(1) == '<' || lex.LookAhead(1) == TOK_SCOPE)))
  {
    // For qualified names (id::), try non-type parameter first
    if(leading_scope || lex.LookAhead(1) == TOK_SCOPE)
    {
      // If the qualified name's final component names a known concept, this is
      // a concept-constrained TYPE parameter ([temp.param]/1) -- e.g.
      // `template<std::__detail::__dereferenceable _Tp>` -- not a non-type
      // parameter.  The leading namespace would otherwise make the parameter
      // look like a non-type parameter of a qualified type, so detect the
      // concept up front and take the concept path directly.
      bool qualified_concept = false;
      {
        cpp_token_buffert::post peek = lex.Save();
        if(leading_scope)
        {
          cpp_tokent sc;
          lex.get_token(sc);
        }
        irep_idt last_component;
        bool scan_ok = true;
        while(true)
        {
          cpp_tokent tk;
          if(!is_identifier(lex.LookAhead(0)))
          {
            scan_ok = false;
            break;
          }
          lex.get_token(tk);
          last_component = tk.data.get(ID_C_base_name);
          // Skip template arguments: Concept<Args...>
          if(lex.LookAhead(0) == '<')
          {
            cpp_tokent lt;
            lex.get_token(lt);
            int depth = 1;
            while(depth > 0)
            {
              int t = lex.get_token(lt);
              if(t == '<')
                ++depth;
              else if(t == '>')
                --depth;
              else if(t == TOK_SHIFTRIGHT && depth >= 2)
                depth -= 2;
              else if(t == 0)
              {
                scan_ok = false;
                break;
              }
            }
          }
          if(lex.LookAhead(0) == TOK_SCOPE)
          {
            cpp_tokent sc;
            lex.get_token(sc);
            continue;
          }
          break;
        }
        lex.Restore(peek);
        if(scan_ok && concept_names.find(last_component) != concept_names.end())
          qualified_concept = true;
      }

      cpp_token_buffert::post nttp_pos = lex.Save();
      cpp_declarationt nttp_decl;
      if(!qualified_concept && rArgDeclaration(nttp_decl))
      {
        int next = lex.LookAhead(0);
        if(next == ',' || next == '>' || next == TOK_SHIFTRIGHT)
        {
          // Heuristic: if after '>' the parameter name appears as
          // a type (e.g., "T f(T x)"), this is a concept-constrained
          // type parameter, not a non-type parameter.
          if(next == '>' && !nttp_decl.declarators().empty())
          {
            const auto &dname = nttp_decl.declarators()[0].name();
            if(
              dname.get_sub().size() == 1 && dname.get_sub()[0].id() == ID_name)
            {
              irep_idt pname = dname.get_sub()[0].get(ID_identifier);
              cpp_token_buffert::post peek = lex.Save();
              cpp_tokent tmp;
              lex.get_token(tmp); // consume >
              if(is_identifier(lex.LookAhead(0)))
              {
                lex.LookAhead(0, tmp);
                if(tmp.data.get(ID_C_base_name) == pname)
                {
                  // Parameter name used as return type — concept!
                  lex.Restore(nttp_pos);
                  goto try_concept_qualified;
                }
              }
              lex.Restore(peek);
            }
          }
          nttp_decl.set(ID_is_type, false);
          hoist_template_parameter_pack_ellipsis(nttp_decl);
          // a template parameter, not a function parameter: declare it as
          // the generic path below does, so `I...' in a later
          // template-argument-list is parsed as a non-type pack expansion
          if(nttp_decl.declarators().size() == 1)
          {
            nttp_decl.declarators().front().set_is_parameter(false);
            add_id(
              nttp_decl.declarators().front().name(),
              new_scopet::kindt::NON_TYPE_TEMPLATE_PARAMETER);
          }
          declaration.swap(nttp_decl);
          return true;
        }
      }
      lex.Restore(nttp_pos);
    try_concept_qualified:
      // NTTP parsing failed for qualified name — might be a
      // concept-constrained parameter (e.g., std::integral T).
      // Skip the is_known_type check and go directly to concept path.
      {
        // Consume the qualified name
        cpp_tokent concept_tk;
        if(leading_scope)
          lex.get_token(concept_tk); // ::
        lex.get_token(concept_tk);
        std::string cname = (leading_scope ? "::" : "") +
                            id2string(concept_tk.data.get(ID_C_base_name));
        while(lex.LookAhead(0) == TOK_SCOPE)
        {
          cpp_tokent tmp;
          lex.get_token(tmp); // ::
          if(is_identifier(lex.LookAhead(0)))
          {
            lex.get_token(tmp);
            cname += "::" + id2string(tmp.data.get(ID_C_base_name));
          }
          else
            break;
        }
        // N5008 [temp.param]/8: a type-constraint `C<A1, ..., An> T'
        // introduces `C<T, A1, ..., An>'; keep the arguments
        irept constraint_args(ID_nil);
        if(lex.LookAhead(0) == '<')
        {
          auto args_pos = lex.Save();
          constraint_args = irept(ID_arguments);
          if(!rTemplateArgs(constraint_args))
          {
            constraint_args = irept(ID_nil);
            lex.Restore(args_pos);
            cpp_tokent tmp;
            lex.get_token(tmp);
            int depth = 1;
            while(depth > 0)
            {
              int t = lex.get_token(tmp);
              if(t == '<')
                ++depth;
              else if(t == '>')
                --depth;
              else if(t == TOK_SHIFTRIGHT && depth >= 2)
                depth -= 2;
              else if(t == 0)
                break;
            }
          }
        }
        // Check if followed by identifier (parameter name)
        if(is_identifier(lex.LookAhead(0)))
        {
          declaration = cpp_declarationt();
          set_location(declaration, concept_tk);
          declaration.set(ID_is_type, true);
          declaration.type() = typet("cpp-template-type");
          // Sanitize concept name for use in identifiers
          {
            std::string sanitized = cname;
            std::string::size_type p;
            while((p = sanitized.find("::")) != std::string::npos)
              sanitized.replace(p, 2, "__");
            declaration.set("#C_concept_constraint", sanitized);
            // the concept's name as written, for the constraint-expression
            // the type-constraint introduces ([temp.param]/9)
            declaration.set("#C_concept_constraint_name", cname);
            if(constraint_args.is_not_nil())
              declaration.add("#C_concept_constraint_args") = constraint_args;
          }
          declaration.declarators().resize(1);
          auto &declarator = declaration.declarators().front();
          declarator = cpp_declaratort();
          cpp_tokent name_tk;
          lex.get_token(name_tk);
          declarator.name() = cpp_namet(name_tk.data.get(ID_C_base_name));
          set_location(declarator.name(), name_tk);
          add_id(
            name_tk.data.get(ID_C_base_name),
            new_scopet::kindt::TYPE_TEMPLATE_PARAMETER);
          if(
            lex.LookAhead(0) == '=' || lex.LookAhead(0) == ',' ||
            lex.LookAhead(0) == '>')
          {
            if(lex.LookAhead(0) == '=')
            {
              cpp_tokent eq;
              lex.get_token(eq);
              typet def;
              if(!rTypeName(def))
              {
                lex.Restore(nttp_pos);
                goto try_default_param;
              }
              declarator.value() = type_exprt(def);
            }
            return true;
          }
        }
        lex.Restore(nttp_pos);
      }
    }
  try_default_param:
    cpp_token_buffert::post pos = lex.Save();

    cpp_tokent concept_tk;
    lex.get_token(concept_tk);

    irep_idt first_name = concept_tk.data.get(ID_C_base_name);
    auto *id_entry = lookup_id(first_name);
    bool is_known_type =
      id_entry != nullptr &&
      (id_entry->kind == new_scopet::kindt::TYPE_TEMPLATE_PARAMETER ||
       id_entry->kind == new_scopet::kindt::TYPEDEF ||
       id_entry->kind == new_scopet::kindt::TAG ||
       id_entry->kind == new_scopet::kindt::CLASS_TEMPLATE ||
       id_entry->kind == new_scopet::kindt::NAMESPACE);

    if(!is_known_type)
    {
      // Skip qualified name: ns::Concept or ns::Concept<Args...>
      bool qual_ok = true;
      while(lex.LookAhead(0) == TOK_SCOPE)
      {
        cpp_tokent tmp_tk;
        lex.get_token(tmp_tk); // consume ::
        if(is_identifier(lex.LookAhead(0)))
          lex.get_token(tmp_tk); // consume next identifier
        else
        {
          qual_ok = false;
          break;
        }
      }

      if(!qual_ok)
      {
        lex.Restore(pos);
        t0 = lex.LookAhead(0);
      }
      else
      {
        // N5008 [temp.param]/8: a type-constraint `C<A1, ..., An> T'
        // introduces `C<T, A1, ..., An>'; keep the arguments
        bool skip_ok = true;
        irept constraint_args(ID_nil);
        if(lex.LookAhead(0) == '<')
        {
          auto args_pos = lex.Save();
          constraint_args = irept(ID_arguments);
          if(!rTemplateArgs(constraint_args))
          {
            constraint_args = irept(ID_nil);
            lex.Restore(args_pos);
            cpp_tokent tmp_tk;
            lex.get_token(tmp_tk); // consume <
            int depth = 1;
            while(depth > 0)
            {
              int t = lex.get_token(tmp_tk);
              if(t == '<')
                ++depth;
              else if(t == '>')
                --depth;
              else if(t == TOK_SHIFTRIGHT && depth >= 2)
                depth -= 2;
              else if(t == 0)
              {
                skip_ok = false;
                break;
              }
            }
          }
          if(!skip_ok)
          {
            lex.Restore(pos);
            t0 = lex.LookAhead(0);
          }
        }

        if(skip_ok)
        {
          declaration = cpp_declarationt();
          set_location(declaration, concept_tk);
          declaration.set(ID_is_type, true);
          declaration.type() = typet("cpp-template-type");
          // Store the concept constraint name for subsumption ordering
          declaration.set(
            "#C_concept_constraint", concept_tk.data.get(ID_C_base_name));
          declaration.set(
            "#C_concept_constraint_name", concept_tk.data.get(ID_C_base_name));
          if(constraint_args.is_not_nil())
            declaration.add("#C_concept_constraint_args") = constraint_args;

          declaration.declarators().resize(1);
          cpp_declaratort &declarator = declaration.declarators().front();
          declarator = cpp_declaratort();
          declarator.name().make_nil();
          declarator.type().make_nil();
          set_location(declarator, concept_tk);

          if(lex.LookAhead(0) == TOK_ELLIPSIS)
          {
            cpp_tokent ellipsis_tk;
            lex.get_token(ellipsis_tk);
            declarator.set_has_ellipsis();
          }

          if(is_identifier(lex.LookAhead(0)))
          {
            cpp_tokent name_tk;
            lex.get_token(name_tk);
            declarator.name() = cpp_namet(name_tk.data.get(ID_C_base_name));
            set_location(declarator.name(), name_tk);
            add_id(
              declarator.name(), new_scopet::kindt::TYPE_TEMPLATE_PARAMETER);
          }

          if(
            lex.LookAhead(0) == '=' || lex.LookAhead(0) == ',' ||
            lex.LookAhead(0) == '>')
          {
            if(lex.LookAhead(0) == '=')
            {
              cpp_tokent eq_tk;
              lex.get_token(eq_tk);
              typet default_type;
              if(!rTypeName(default_type))
              {
                lex.Restore(pos);
                t0 = lex.LookAhead(0);
              }
              else
              {
                declarator.value() = exprt(ID_type);
                declarator.value().type().swap(default_type);
                return true;
              }
            }
            else
              return true;
          }
          else
          {
            lex.Restore(pos);
            t0 = lex.LookAhead(0);
          }
        }
      } // end else(qual_ok)
    }
    else
    {
      lex.Restore(pos);
      t0 = lex.LookAhead(0);
    }
  }

  if((t0 == TOK_CLASS || t0 == TOK_TYPENAME))
  {
    cpp_token_buffert::post pos = lex.Save();

    cpp_tokent tk1;
    lex.get_token(tk1);

    declaration = cpp_declarationt();
    set_location(declaration, tk1);

    declaration.set(ID_is_type, true);
    declaration.type() = typet("cpp-template-type");

    declaration.declarators().resize(1);
    cpp_declaratort &declarator = declaration.declarators().front();

    declarator = cpp_declaratort();
    declarator.name().make_nil();
    declarator.type().make_nil();
    set_location(declarator, tk1);

    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      cpp_tokent tk2;
      lex.get_token(tk2);
      declarator.set_has_ellipsis();
    }

    if(is_identifier(lex.LookAhead(0)))
    {
      cpp_tokent tk2;
      lex.get_token(tk2);

      declarator.name() = cpp_namet(tk2.data.get(ID_C_base_name));
      set_location(declarator.name(), tk2);

      add_id(declarator.name(), new_scopet::kindt::TYPE_TEMPLATE_PARAMETER);
    }

    if(lex.LookAhead(0)=='=')
    {
      if(declarator.get_has_ellipsis())
        return false;

      typet default_type;

      lex.get_token(tk1);
      if(!rTypeName(default_type))
        return false;

      declarator.value()=exprt(ID_type);
      declarator.value().type().swap(default_type);
    }

    if(lex.LookAhead(0)==',' ||
       lex.LookAhead(0)=='>')
      return true;

    lex.Restore(pos);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rTempArgDeclaration 1\n";
#endif

  if(t0==TOK_TEMPLATE)
  {
    TemplateDeclKind kind;

    typet template_type;

    if(!rTemplateDecl2(template_type, kind))
      return false;

    cpp_tokent tk1;

    // type-parameter-key: `class', or `typename' (N5008 [temp.param]/1, since
    // C++17; G++ accepts it in earlier modes, too)
    const int key = lex.get_token(tk1);
    if(key != TOK_CLASS && key != TOK_TYPENAME)
      return false;

    declaration = cpp_declarationt();
    set_location(declaration, tk1);

    declaration.set(ID_is_type, true);
    declaration.type() = template_type;

    declaration.declarators().resize(1);
    cpp_declaratort &declarator = declaration.declarators().front();

    declarator = cpp_declaratort();
    declarator.name().make_nil();
    declarator.type().make_nil();
    set_location(declarator, tk1);

    if(lex.LookAhead(0) == ',' || lex.LookAhead(0) == '>')
      return true;

    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      cpp_tokent tk2;
      lex.get_token(tk2);
      declarator.set_has_ellipsis();
      // N5008 [temp.param]/1: the identifier of a template template
      // parameter pack is optional, too (`template <template <class...>
      // class...> struct L', Catch2's TEMPLATE_TEST_CASE)
      if(lex.LookAhead(0) == ',' || lex.LookAhead(0) == '>')
        return true;
    }

    if(is_identifier(lex.LookAhead(0)))
    {
      cpp_tokent tk2;
      lex.get_token(tk2);

      declarator.name() = cpp_namet(tk2.data.get(ID_C_base_name));
      set_location(declarator.name(), tk2);

      add_id(declarator.name(), new_scopet::kindt::TYPE_TEMPLATE_PARAMETER);
    }
    else
      return false;

    if(lex.LookAhead(0) == '=')
    {
      if(declarator.get_has_ellipsis())
        return false;

      typet default_type;

      lex.get_token(tk1);
      if(!rTypeName(default_type))
        return false;

      declarator.value() = exprt(ID_type);
      declarator.value().type().swap(default_type);
    }
  }
  else
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::rTempArgDeclaration 2\n";
#endif

    declaration = cpp_declarationt();
    declaration.set(ID_is_type, false);

    if(!rTypeSpecifier(declaration.type(), true))
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::rTempArgDeclaration 3\n";
#endif

    declaration.declarators().resize(1);
    cpp_declaratort &declarator = declaration.declarators().front();

    bool is_pack = false;
    if(lex.LookAhead(0)==TOK_ELLIPSIS)
    {
      cpp_tokent tk2;
      lex.get_token(tk2);
      is_pack = true;
    }

    if(!rDeclarator(declarator, kArgDeclarator, true, false))
      return false;

    if(is_pack)
      declarator.set_has_ellipsis();
    hoist_template_parameter_pack_ellipsis(declaration);

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::rTempArgDeclaration 4\n";
#endif

    add_id(declarator.name(), new_scopet::kindt::NON_TYPE_TEMPLATE_PARAMETER);

    exprt &value=declarator.value();

    if(lex.LookAhead(0)=='=')
    {
      if(declarator.get_has_ellipsis())
        return false;

      cpp_tokent tk;

      lex.get_token(tk);
      if(!rConditionalExpr(value, true))
        return false;
    }
    else
      value.make_nil();
  }

  return true;
}

/*
  explicit.instantiation                              [temp.explicit]
  : EXTERN TEMPLATE declaration

  C++11 [temp.explicit] (A.12)
*/
bool Parser::rExternTemplateDecl(cpp_declarationt &decl)
{
  cpp_tokent tk1, tk2;

  if(lex.get_token(tk1)!=TOK_EXTERN)
    return false;

  if(lex.get_token(tk2)!=TOK_TEMPLATE)
    return false;

  if(!rDeclaration(decl))
    return false;

  // C++11 [temp.explicit]: An explicit instantiation declaration
  // (extern template) suppresses implicit instantiation. Since CBMC
  // analyses source code without linking against precompiled libraries,
  // we discard extern template declarations for FUNCTIONS so that the
  // template will be implicitly instantiated when needed. Class extern
  // templates are kept because they affect struct layout.
  // Only skip function extern templates, free functions (unqualified
  // names) and member functions (`extern template int box<char>::put(long);',
  // a function declarator): N5008 [temp.explicit]/12 makes such a
  // declaration suppress only the implicit instantiation, and the program
  // must contain the explicit instantiation definition, which defines the
  // same specialization the implicit instantiation does.  Kept, it declared
  // a bodiless member hiding the member template.  Class extern templates
  // are kept (they affect struct layout).
  if(
    !decl.declarators().empty() &&
    (!decl.declarators()[0].name().is_qualified() ||
     decl.declarators()[0].type().id() == ID_function_type))
  {
    cpp_declarationt empty;
    empty.type().make_nil();
    decl.swap(empty);
    return true;
  }

  // For class extern templates, mark as extern (original behavior).
  decl.storage_spec().set_extern();

  return true;
}

/*
  simple.declaration                                  [dcl.pre]
  : decl.specifier.seq? init.declarator.list? ';'
  | attribute.specifier.seq decl.specifier.seq? init.declarator.list ';'

  function.definition                                 [dcl.fct.def]
  : attribute.specifier.seq? decl.specifier.seq? declarator
    virt.specifier.seq? function.body

  The parser splits declarations into three cases:
  - integral.declaration: decl-specifier-seq starts with an integral type
    or class/enum specifier
  - const.declaration: starts with cv-qualifier followed by '*' or identifier
  - other.declaration: decl-specifier-seq starts with a name (user-defined type)

  Note: if you modify this function, look at declaration.statement, too.
  Note: this regards a statement like "T (a);" as a constructor
        declaration.  See isConstructorDecl().

  C++11 [dcl.dcl], [dcl.fct.def] (A.6, A.7)
*/

/// A declaration, numbered in the order its parsing completes
/// (ID_C_source_order): N5008 [basic.lookup.unqual]/4 makes a name visible
/// only after its declaration, and the front end converts some bodies (of
/// member functions, [class.mem.general]/9.1) only at the end of the
/// translation unit.
/// Whether the decl-specifier-seq \p type carries the attribute \p id.
static bool has_attribute(const typet &type, const irep_idt &id)
{
  if(type.id() == id)
    return true;
  if(type.id() != ID_merged_type)
    return false;
  for(const typet &subtype : to_type_with_subtypes(type).subtypes())
    if(has_attribute(subtype, id))
      return true;
  return false;
}

bool Parser::rDeclaration(cpp_declarationt &declaration)
{
  if(!rDeclarationBody(declaration))
    return false;
  declaration.set(ID_C_source_order, ++declaration_counter);
  return true;
}

bool Parser::rDeclarationBody(cpp_declarationt &declaration)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rDeclaration 0.1  token: "
            << lex.LookAhead(0) << '\n';
#endif

  if(!optAttribute(declaration.type()))
    return false;
  // N5008 [dcl.attr.nouniqueaddr]/1, recorded on the declaration: the
  // decl-specifier-seq, the attributes in it included, is replaced by the
  // type it denotes before the members are declared
  // (typecheck_compound_declarator)
  for(const irep_idt &id :
      {irep_idt{"no_unique_address"}, irep_idt{"msvc_no_unique_address"}})
  {
    if(has_attribute(declaration.type(), id))
      declaration.set(id, true);
  }

  // C++11 [dcl.align]: alignas is an alignment-specifier, part of
  // attribute-specifier-seq
  if(!optAlignas(declaration.type()))
    return false;

  cpp_member_spect member_spec;
  if(!optMemberSpec(member_spec))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rDeclaration 0.2\n";
#endif

  cpp_storage_spect storage_spec;
  if(!optStorageSpec(storage_spec))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rDeclaration 1\n";
#endif

  // After storage spec (e.g., constexpr), there may be additional member
  // specifiers like inline. GCC 16 libstdc++ uses "friend constexpr inline".
  if(!optMemberSpec(member_spec))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rDeclaration 3\n";
#endif

  typet cv_q, integral;
  cv_q.make_nil();

  if(!optCvQualify(cv_q))
    return false;

  if(member_spec.is_empty())
    if(!optMemberSpec(member_spec))
      return false;

  // added these two to do "const static volatile int i=1;"
  if(!optStorageSpec(storage_spec))
    return false;

  if(!optCvQualify(cv_q))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rDeclaration 4\n";
#endif

  // Skip __attribute__ before integral type (libc++ pattern:
  // inline __attribute__(...) bool friend operator==)
  if(!optAttribute(declaration.type()))
    return false;

  if(!optIntegralTypeOrClassSpec(integral))
    return false;

  // Handle specifiers after type (e.g., void constexpr, bool friend)
  if(!optStorageSpec(storage_spec))
    return false;
  if(!optMemberSpec(member_spec))
    return false;
  if(!optCvQualify(cv_q))
    return false;

  if(integral.is_not_nil())
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rDeclaration 5\n";
#endif
    return
      rIntegralDeclaration(
        declaration, storage_spec, member_spec, integral, cv_q);
  }
  else
  {
    int t=lex.LookAhead(0);

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rDeclaration 6 " << t
              << '\n';
#endif

    if(
      cv_q.is_not_nil() &&
      ((is_identifier(t) && lex.LookAhead(1) == '=') || t == '*'))
    {
      return rConstDeclaration(declaration);
    }
    else
      return rOtherDeclaration(declaration, storage_spec, member_spec, cv_q);
  }
}

/* single declaration, for use in a condition (controlling
   expression of switch/while/if) */
bool Parser::rSimpleDeclaration(cpp_declarationt &declaration)
{
  typet cv_q, integral;

  /* no member specification permitted here, and no
     storage specifier:
        type-specifier ::=
           simple-type-specifier
           class-specifier
           enum-specifier
           elaborated-type-specifier
           cv-qualifier */

  cv_q.make_nil();

  if(!optCvQualify(cv_q))
    return false;

  if(!optIntegralTypeOrClassSpec(integral))
    return false;

  if(integral.is_nil() &&
     !rName(integral))
    return false;

  // C++20 constrained auto: ConceptName auto
  if(integral.is_not_nil() && lex.LookAhead(0) == TOK_AUTO)
  {
    cpp_tokent auto_tk;
    lex.get_token(auto_tk);
    integral = typet(ID_auto);
    set_location(integral, auto_tk);
  }

  // N5008 [dcl.type.general]/2: cv-qualifiers may also follow the type name
  // in the decl-specifier-seq (`if(S const &s = f())', Catch2's SECTION)
  if(!optCvQualify(cv_q))
    return false;

  /* no type-specifier so far -> can't be a declaration */
  if(integral.is_nil())
    return false;

  merge_types(cv_q, integral);

  declaration.type().swap(integral);

  cpp_declaratort declarator;
  if(!rDeclarator(declarator, kDeclarator, true, true))
    return false;

  // there really _has_ to be an initializer: a brace-or-equal-initializer
  // (N5008 [stmt.pre]/1), `= expression', `= {...}' or `{...}' (Google Test's
  // `if (const AssertionResultExpectation gtest_are_ = {...})')

  if(lex.LookAhead(0) == '{')
  {
    if(!rInitializeExpr(declarator.value()))
      return false;
    mark_direct_list_init(declarator.value());
  }
  else
  {
    if(lex.LookAhead(0) != '=')
      return false;

    cpp_tokent eqs;
    lex.get_token(eqs);

    if(lex.LookAhead(0) == '{')
    {
      if(!rInitializeExpr(declarator.value()))
        return false;
    }
    else if(!rExpression(declarator.value(), false))
      return false;
  }

  declaration.declarators().push_back(declarator);

  return true;
}

bool Parser::rIntegralDeclaration(
  cpp_declarationt &declaration,
  cpp_storage_spect &storage_spec,
  cpp_member_spect &member_spec,
  typet &integral,
  typet &cv_q)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ')
            << "Parser::rIntegralDeclaration 1  token: "
            << static_cast<char>(lex.LookAhead(0)) << '\n';
#endif

  if(!optCvQualify(cv_q))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rIntegralDeclaration 2\n";
#endif

  merge_types(cv_q, integral);

  // `struct S { ... } __attribute__((packed, aligned(16)))`: the trailing
  // attributes were read as cv-qualifiers and merged in front of the class
  // (user-reported on a class TEMPLATE, where the merged_type is then not a
  // class template at all: "class templates must not be anonymous", and
  // every later use of the name fails).  Fold them onto the class node.
  if(
    integral.id() == ID_merged_type &&
    std::any_of(
      to_type_with_subtypes(integral).subtypes().begin(),
      to_type_with_subtypes(integral).subtypes().end(),
      [](const typet &t)
      {
        return (t.id() == ID_struct || t.id() == ID_union) &&
               t.find(ID_body).is_not_nil();
      }))
  {
    unwrap_attributed_class_spec(integral);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rIntegralDeclaration 3\n";
#endif

  // rDeclaration may already have merged leading specifiers into
  // declaration.type() -- notably alignas (N5008 [dcl.align]: the
  // alignment-specifier appertains to the entity being declared).  A
  // plain swap would silently discard them (alignas(int) was lost this
  // way); merge instead.
  if(declaration.type().is_not_nil() && !declaration.type().id().empty())
  {
    // declaration.type() may be a merged_type whose seed was the
    // default-constructed (empty-id) typet; merge only the meaningful
    // specifiers.
    if(declaration.type().id() == ID_merged_type)
    {
      for(const typet &sub :
          to_type_with_subtypes(declaration.type()).subtypes())
      {
        if(!sub.id().empty() && sub.is_not_nil())
          merge_types(sub, integral);
      }
    }
    else
      merge_types(declaration.type(), integral);
  }
  declaration.type().swap(integral);
  declaration.storage_spec().swap(storage_spec);
  declaration.member_spec().swap(member_spec);

  cpp_tokent tk;

  switch(lex.LookAhead(0))
  {
  case ';':
#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::rIntegralDeclaration 4\n";
#endif

    lex.get_token(tk);
    return true;

  case ':':        // bit field
#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::rIntegralDeclaration 5\n";
#endif

    lex.get_token(tk);

    {
      exprt width;

      if(!rExpression(width, false))
        return false;

      if(lex.get_token(tk)!=';')
        return false;

      // N5008 [class.bit]/2: an unnamed bit-field is not a member, but it
      // still occupies its bits (`struct { char c; int : 3; char d; }' is 3
      // bytes, and `int : 0' aligns the next bit-field to an int
      // boundary).  Keep it as a nameless declarator; the typechecker gives
      // the component an anonymous name.  It used to be discarded.
      cpp_declaratort declarator;
      set_location(declarator, tk);
      typet bit_field_type(ID_c_bit_field);
      bit_field_type.set(ID_size, width);
      bit_field_type.add_subtype().make_nil();
      set_location(bit_field_type, tk);
      declarator.type() = std::move(bit_field_type);
      declaration.declarators().push_back(declarator);
    }
    return true;

  default:
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rIntegralDeclaration 6 "
              << lex.LookAhead(0) << '\n';
#endif

    // Handle late storage/member specifiers after class body:
    // struct S { ... } inline constexpr s{};
    {
      int la = lex.LookAhead(0);
      while(la == TOK_INLINE || la == TOK_CONSTEXPR || la == TOK_CONSTEVAL ||
            la == TOK_STATIC || la == TOK_EXTERN)
      {
        cpp_tokent spec_tk;
        lex.get_token(spec_tk);
        switch(la)
        {
        case TOK_INLINE:
          declaration.member_spec().set_inline(true);
          break;
        case TOK_CONSTEXPR:
          declaration.storage_spec().set_constexpr();
          break;
        case TOK_STATIC:
          declaration.storage_spec().set_static();
          break;
        case TOK_EXTERN:
          declaration.storage_spec().set_extern();
          break;
        default:
          break;
        }
        la = lex.LookAhead(0);
      }
    }

    if(!rDeclarators(declaration.declarators(), true))
      return false;

    // handle trailing return type: `auto f() -> T` declares T.  Only a
    // subtype written after `->` qualifies -- for `auto *f()` / `auto &f()`
    // ([dcl.spec.auto.general]/4: the placeholder may be followed by a
    // ptr-operator) the function type's subtype is that ptr-operator with a
    // nil pointee, and moving it into the declaration type lost the `auto`
    // (the return type became `<<type:nil>> *`).
    if(
      declaration.type().id() == ID_auto &&
      declaration.declarators().size() == 1 &&
      declaration.declarators().front().type().id() == ID_function_type &&
      declaration.declarators().front().type().get_bool(
        ID_C_trailing_return_type) &&
      declaration.declarators().front().type().add_subtype().is_not_nil())
    {
      declaration.type() =
        to_type_with_subtype(declaration.declarators().front().type())
          .subtype();
      declaration.declarators().front().type().add_subtype().make_nil();
      declaration.declarators().front().type().remove(
        ID_C_trailing_return_type);
      // the type is still in the parameters' scope ([basic.scope.param]/1)
      declaration.set(ID_C_trailing_return_type, true);
    }

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::rIntegralDeclaration 7\n";
#endif

    if(!declaration.declarators().empty())
    {
      if(!rContractAttributes(declaration.declarators().front().type()))
        return false;
    }

    if(lex.LookAhead(0)==';')
    {
#ifdef DEBUG
      std::cout << std::string(__indent, ' ')
                << "Parser::rIntegralDeclaration 8 "
                << declaration.pretty() << '\n';
#endif
      lex.get_token(tk);
      return true;
    }
    else
    {
#ifdef DEBUG
      std::cout << std::string(__indent, ' ')
                << "Parser::rIntegralDeclaration 9\n";
#endif

      if(declaration.declarators().size()!=1)
        return false;

      if(!rFunctionBody(declaration.declarators().front()))
        return false;

#ifdef DEBUG
      std::cout << std::string(__indent, ' ')
                << "Parser::rIntegralDeclaration 10\n";
#endif

      return true;
    }
  }
}

bool Parser::rConstDeclaration(cpp_declarationt &declaration)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rConstDeclaration\n";
#endif

  if(!rDeclarators(declaration.declarators(), false))
    return false;

  if(lex.LookAhead(0)!=';')
    return false;

  cpp_tokent tk;
  lex.get_token(tk);

  return true;
}

bool Parser::rOtherDeclaration(
  cpp_declarationt &declaration,
  cpp_storage_spect &storage_spec,
  cpp_member_spect &member_spec,
  typet &cv_q)
{
  typet type_name;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 1\n";
#endif

  if(!rName(type_name))
    return false;

  // C++20 constrained auto: ConceptName auto
  if(lex.LookAhead(0) == TOK_AUTO)
  {
    cpp_tokent auto_tk;
    lex.get_token(auto_tk);
    type_name = typet(ID_auto);
    set_location(type_name, auto_tk);
  }

  merge_types(cv_q, type_name);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 2\n";
#endif

  // Handle specifiers after type name
  // (e.g., typename T::type __attribute__(...) constexpr f())
  if(!optAttribute(type_name))
    return false;
  if(!optMemberSpec(member_spec))
    return false;
  if(!optStorageSpec(storage_spec))
    return false;
  if(!optCvQualify(cv_q))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 3\n";
#endif

  bool is_constructor = isConstructorDecl();
  bool is_operator = false;

  if(is_constructor)
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 4\n";
#endif

    DATA_INVARIANT(!type_name.get_sub().empty(), "type name details expected");

    for(std::size_t i=0; i < type_name.get_sub().size(); i++)
    {
      if(type_name.get_sub()[i].id() == ID_operator)
      {
        is_operator = true;
        break;
      }
    }
  }

  // N5008 [temp.res.general]/4 + [class.ctor.general]/1: a name
  // introduced with `typename` denotes a TYPE; a constructor has no
  // type and its declarator-id is never `typename`-qualified.  Without
  // this, a statement such as `typename get_typet<I, Ts...>::type
  // (ts...);` (a functional cast to a dependent member type, the shape
  // of make_shared's placement-new argument) parses as a constructor
  // declaration and its "member initializer" later crashes the
  // type-checker.  [stmt.ambig]/1 resolves the ambiguity in favour of
  // a declaration only when the statement can BE a declaration.
  if(is_constructor && type_name.get_bool(ID_typename))
    is_constructor = false;

  if(is_operator && is_constructor)
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 5\n";
#endif

    // it's a conversion operator
    typet type = type_name;
    type.get_sub().erase(type.get_sub().begin());

    cpp_declaratort conv_operator_declarator;
    typet trailing_return_type;
    if(!rConstructorDecl(
        conv_operator_declarator, type_name, trailing_return_type))
      return false;

    type_name=typet("cpp-cast-operator");

    declaration.declarators().push_back(conv_operator_declarator);
  }
  else if(cv_q.is_nil() && is_constructor)
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 6\n";
#endif

    DATA_INVARIANT(!type_name.get_sub().empty(), "type name details expected");

    bool is_destructor=false;
    for(const auto &irep : type_name.get_sub())
    {
      if(irep.id() == "~")
      {
        is_destructor=true;
        break;
      }
    }

    cpp_declaratort constructor_declarator;
    typet trailing_return_type;
    if(!rConstructorDecl(
        constructor_declarator, type_name, trailing_return_type))
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 7\n";
#endif

    // type_name above is the name declarator, not the return type
    if(storage_spec.is_auto())
      type_name=trailing_return_type;
    else if(trailing_return_type.is_not_nil())
    {
      // N5008 [temp.deduct.guide]: a deduction-guide is written as
      //   template-name ( parameter-declaration-clause )
      //     -> simple-template-id ;
      // It parses like a constructor (its name is a class[-template] name) but,
      // unlike a real constructor, carries a trailing return type naming the
      // guided specialization.  Preserve that type as the declaration type and
      // flag the declarator so the type checker registers a deduction guide
      // rather than dropping the return type and treating it as a constructor.
      type_name = trailing_return_type;
      constructor_declarator.set("#is_deduction_guide", true);
    }
    else
      type_name=typet(is_destructor?ID_destructor:ID_constructor);

    declaration.declarators().push_back(constructor_declarator);
  }
  else if(!member_spec.is_empty() && lex.LookAhead(0)==';')
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 8\n";
#endif

    // friend simple-type-specifier ';'  (e.g. `friend B;`), N5008
    // [class.friend]/3: a friend declaration whose type-specifier designates a
    // class type declares that class as a friend.  Fall through to the common
    // tail (below) so the named type is swapped into declaration.type() and the
    // member-specifier (friend) is recorded, exactly as for the elaborated form
    // `friend class B;`.  Previously this branch consumed the ';' and returned
    // without populating the declaration, so the friendship was silently
    // dropped and the befriended class was wrongly denied access to private
    // members.  The trailing ';' is consumed by the common tail.
  }
  else
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 9\n";
#endif

    if(!optCvQualify(cv_q))
      return false;

    merge_types(cv_q, type_name);

    if(!rDeclarators(declaration.declarators(), false))
      return false;
  }

  // As in rIntegralDeclaration: rDeclaration may already have merged
  // leading specifiers into declaration.type() -- notably alignas (N5008
  // [dcl.align]) -- which a plain swap would discard (`alignas(32) T m;'
  // with a typedef-name T lost its alignment, unlike `alignas(32) short m;').
  if(declaration.type().is_not_nil() && !declaration.type().id().empty())
  {
    if(declaration.type().id() == ID_merged_type)
    {
      for(const typet &sub :
          to_type_with_subtypes(declaration.type()).subtypes())
      {
        if(!sub.id().empty() && sub.is_not_nil())
          merge_types(sub, type_name);
      }
    }
    else
      merge_types(declaration.type(), type_name);
  }
  declaration.type().swap(type_name);
  declaration.storage_spec().swap(storage_spec);
  declaration.member_spec().swap(member_spec);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 10\n";
#endif

  if(!declaration.declarators().empty())
  {
    if(!rContractAttributes(declaration.declarators().front().type()))
      return false;
  }

  if(lex.LookAhead(0)==';')
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 11\n";
#endif

    cpp_tokent tk;
    lex.get_token(tk);
  }
  else
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclaration 12\n";
#endif

    if(declaration.declarators().size()!=1)
      return false;

    if(!rFunctionBody(declaration.declarators().front()))
      return false;
  }

  return true;
}

/*
  This returns true for an declaration like:
        T (a);
  even if a is not a type name.  This is a bug according to the ANSI
  specification, but I believe none says "T (a);" for a variable
  declaration.
*/
bool Parser::isConstructorDecl()
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::isConstructorDecl "
            << lex.LookAhead(0) << "  " << lex.LookAhead(1) << '\n';
#endif

  if(lex.LookAhead(0)!='(')
    return false;
  else
  {
    int t=lex.LookAhead(1);
    if(t=='*' || t=='&' || t=='(')
      return false;        // it's a declarator
    else if(t==TOK_STDCALL || t==TOK_FASTCALL || t==TOK_CLRCALL || t==TOK_CDECL)
      return false;        // it's a declarator
    else if(isPtrToMember(1))
      return false;        // declarator (::*)
    else if(is_identifier(t))
    {
      // Ambiguous. Do some more look-ahead.
      if(lex.LookAhead(2)==')' &&
         lex.LookAhead(3)=='(')
        return false; // must be declarator (decl)(...)
    }

    // maybe constructor
    return true;
  }
}

/*
  ptr.to.member (lookahead check)                     [dcl.mptr]
  : '::'? (identifier template.args? '::')+ '*'

  C++11 [dcl.mptr] (A.7)
*/
bool Parser::isPtrToMember(int i)
{
  int t0=lex.LookAhead(i++);

  if(t0==TOK_SCOPE)
      t0=lex.LookAhead(i++);

  while(is_identifier(t0))
  {
    int t=lex.LookAhead(i++);
    if(t=='<')
    {
      int n=1;
      while(n > 0)
      {
        int u=lex.LookAhead(i++);
        if(u=='<')
          ++n;
        else if(u=='>')
          --n;
        else if(u=='(')
        {
          int m=1;
          while(m > 0)
          {
            int v=lex.LookAhead(i++);
            if(v=='(')
                ++m;
            else if(v==')')
                --m;
            else if(v=='\0' || v==';' || v=='}')
                return false;
          }
        }
        else if(u=='\0' || u==';' || u=='}')
          return false;
      }

      t=lex.LookAhead(i++);
    }

    if(t!=TOK_SCOPE)
      return false;

    t0=lex.LookAhead(i++);

    if(t0=='*')
      return true;
  }

  return false;
}

/*
  function.specifier                                  [dcl.fct.spec]
  : INLINE | VIRTUAL | EXPLICIT

  Also handles FRIEND, which is a decl-specifier.

  C++11 [dcl.fct.spec] (A.6)
*/
bool Parser::optMemberSpec(cpp_member_spect &member_spec)
{
  int t=lex.LookAhead(0);

  while(
    t == TOK_FRIEND || t == TOK_INLINE || t == TOK_VIRTUAL ||
    t == TOK_EXPLICIT || t == TOK_MSC_FORCEINLINE)
  {
    cpp_tokent tk;
    lex.get_token(tk);

    switch(t)
    {
    case TOK_INLINE:
    case TOK_MSC_FORCEINLINE:
      member_spec.set_inline(true);
      break;
    case TOK_VIRTUAL:  member_spec.set_virtual(true); break;
    case TOK_FRIEND:   member_spec.set_friend(true); break;
    case TOK_EXPLICIT:
      member_spec.set_explicit(true);
      // N5008 [dcl.fct.spec]/4 (C++20): explicit(constant-expression) --
      // the function is explicit iff the converted expression is true.  The
      // condition is kept and evaluated when the member is declared (it is
      // usually dependent: `explicit(!is_convertible_v<U, T>)').
      if(lex.LookAhead(0) == '(')
      {
        cpp_tokent op;
        lex.get_token(op);
        exprt condition;
        if(!rCommaExpression(condition))
          return false;
        if(lex.get_token(op) != ')')
          return false;
        member_spec.add(ID_C_explicit_condition) = condition;
      }
      break;
    default: UNREACHABLE;
    }

    // Skip __attribute__((...)) between member specifiers
    {
      typet discard;
      discard.make_nil();
      if(!optAttribute(discard))
        return false;
    }

    t=lex.LookAhead(0);
  }

  return true;
}

/*
  storage.class.specifier                             [dcl.stc]
  : REGISTER | STATIC | THREAD_LOCAL | EXTERN | MUTABLE

  Also handles CONSTEXPR, which is a decl-specifier per C++11 [dcl.spec].

  C++11 [dcl.stc] (A.6)
*/
bool Parser::optStorageSpec(cpp_storage_spect &storage_spec)
{
  int t=lex.LookAhead(0);

  if(
    t == TOK_STATIC || t == TOK_EXTERN || (t == TOK_AUTO && !cpp11) ||
    t == TOK_REGISTER || t == TOK_MUTABLE || t == TOK_GCC_ASM ||
    t == TOK_THREAD_LOCAL || t == TOK_CONSTEXPR || t == TOK_CONSTEVAL ||
    t == TOK_CONSTINIT)
  {
    cpp_tokent tk;
    lex.get_token(tk);

    switch(t)
    {
    case TOK_STATIC: storage_spec.set_static(); break;
    case TOK_EXTERN: storage_spec.set_extern(); break;
    case TOK_AUTO: storage_spec.set_auto(); break;
    case TOK_REGISTER: storage_spec.set_register(); break;
    case TOK_MUTABLE: storage_spec.set_mutable(); break;
    case TOK_GCC_ASM: storage_spec.set_asm(); break;
    case TOK_THREAD_LOCAL: storage_spec.set_thread_local(); break;
    case TOK_CONSTEXPR:
      storage_spec.set_constexpr();
      break;
    // C++20 consteval: an immediate function is a constexpr function
    // ([dcl.constexpr]/2) whose calls are constant-evaluated
    case TOK_CONSTEVAL:
      storage_spec.set_constexpr();
      break;
    // N5008 [dcl.constinit]/1-2: constinit requires constant initialization
    // but, unlike constexpr, does not make the variable const
    case TOK_CONSTINIT:
      storage_spec.set_constinit();
      break;
    default: UNREACHABLE;
    }

    set_location(storage_spec, tk);
  }

  return true;
}

/*
  cv.qualifier.seq                                    [dcl.type.cv]
  : (CONST | VOLATILE)+

  Also accepts RESTRICT as a GCC extension.

  C++11 [dcl.type.cv] (A.6): constexpr is a decl-specifier, handled by
  optStorageSpec.
*/
bool Parser::optCvQualify(typet &cv)
{
  for(;;)
  {
    int t=lex.LookAhead(0);
    if(
      t == TOK_CONST || t == TOK_VOLATILE || t == TOK_RESTRICT ||
      t == TOK_PTR32 || t == TOK_PTR64 || t == TOK_GCC_ATTRIBUTE ||
      t == TOK_GCC_ASM || t == TOK_ATOMIC_TYPE_QUALIFIER)
    {
      cpp_tokent tk;
      lex.get_token(tk);
      typet p;

      switch(t)
      {
      case TOK_CONST:
        p=typet(ID_const);
        set_location(p, tk);
        merge_types(p, cv);
        break;

      case TOK_VOLATILE:
        p=typet(ID_volatile);
        set_location(p, tk);
        merge_types(p, cv);
        break;

      case TOK_RESTRICT:
        p=typet(ID_restrict);
        set_location(p, tk);
        merge_types(p, cv);
        break;

      case TOK_PTR32:
        p=typet(ID_ptr32);
        set_location(p, tk);
        merge_types(p, cv);
        break;

      case TOK_PTR64:
        p=typet(ID_ptr64);
        set_location(p, tk);
        merge_types(p, cv);
        break;

      case TOK_GCC_ATTRIBUTE:
        if(!rGCCAttribute(cv))
          return false;
        break;

      case TOK_GCC_ASM:
        // asm post-declarator
        // this is stuff like
        // int x __asm("asd")=1, y;
        if(lex.get_token(tk)!='(')
          return false;
        if(!rString(tk))
          return false;
        if(lex.get_token(tk)!=')')
          return false;
        break;

      case TOK_ATOMIC_TYPE_QUALIFIER:
        // C11 _Atomic qualifier — ignore in C++ mode
        break;

      default:
        UNREACHABLE;
        break;
      }
    }
    else
      break;
  }

  return true;
}

/*
  alignment.specifier                                 [dcl.align]
  : ALIGNAS '(' type.id '...'? ')'
  | ALIGNAS '(' assignment.expression '...'? ')'

  C++11 [dcl.align] (A.6)
*/
bool Parser::optAlignas(typet &cv)
{
  // N5008 [dcl.attr.grammar]/1: an attribute-specifier-seq is a sequence of
  // attribute-specifiers, each of which may be an alignment-specifier; and
  // [dcl.align]/4: the strictest of them applies (`alignas(A) alignas(B)
  // unsigned char _Stackbuf[4096];' in the MSVC STL's <regex>)
  if(lex.LookAhead(0) != TOK_ALIGNAS)
    return true;
  typet combined;
  combined.make_nil();
  while(lex.LookAhead(0) == TOK_ALIGNAS)
  {
    typet one;
    one.make_nil();
    if(!optAlignasOne(one) || one.id() != ID_aligned)
      return false;
    if(combined.is_nil())
      combined = std::move(one);
    else
    {
      // the larger of the two alignments
      const exprt &a = static_cast<const exprt &>(combined.find(ID_size));
      const exprt &b = static_cast<const exprt &>(one.find(ID_size));
      exprt greater{ID_gt};
      greater.add_to_operands(exprt{a}, exprt{b});
      exprt larger{ID_if};
      larger.add_to_operands(std::move(greater), exprt{a}, exprt{b});
      combined.add(ID_size) = std::move(larger);
    }
  }
  merge_types(combined, cv);
  return true;
}

bool Parser::optAlignasOne(typet &cv)
{
  if(lex.LookAhead(0)!=TOK_ALIGNAS)
    return true;

  cpp_tokent tk;
  lex.get_token(tk);

  if(lex.LookAhead(0)!='(')
    return false;

  typet tname;
  cpp_tokent op, cp;
  lex.get_token(op);
  cpp_token_buffert::post pos = lex.Save();

  if(rTypeName(tname))
  {
    if(lex.get_token(cp)==')')
    {
      exprt exp(ID_alignof);
      exp.add(ID_type_arg).swap(tname);
      set_location(exp, tk);

      typet attr(ID_aligned);
      set_location(attr, tk);
      attr.add(ID_size, exp);

      merge_types(attr, cv);

      return true;
    }
  }

  lex.Restore(pos);

  exprt exp;

  if(!rCommaExpression(exp))
    return false;

  if(lex.get_token(cp)==')')
  {
    typet attr(ID_aligned);
    set_location(attr, tk);
    attr.add(ID_size, exp);

    merge_types(attr, cv);

    return true;
  }

  return false;
}

bool Parser::rGCCAttribute(typet &t)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rGCCAttribute "
            << lex.LookAhead(0);
#endif
  cpp_tokent tk;
  lex.get_token(tk);

  switch(tk.kind)
  {
  case '(':
    if(lex.LookAhead(0)!=')')
      rGCCAttribute(t);

    if(lex.LookAhead(0)!=')')
      return false;
    lex.get_token(tk);
    return true;

  case TOK_GCC_ATTRIBUTE_PACKED:
    {
      typet attr(ID_packed);
      set_location(attr, tk);
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_TRANSPARENT_UNION:
    {
      typet attr(ID_transparent_union);
      set_location(attr, tk);
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_VECTOR_SIZE:
    {
      cpp_tokent tk2, tk3;

      if(lex.get_token(tk2)!='(')
        return false;

      exprt exp;
      if(!rCommaExpression(exp))
        return false;

      if(lex.get_token(tk3)!=')')
        return false;

      type_with_subtypet attr(ID_frontend_vector, uninitialized_typet{});
      attr.set(ID_size, exp);
      attr.add_source_location()=exp.source_location();
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_ALIGNED:
    {
      typet attr(ID_aligned);
      set_location(attr, tk);

      if(lex.LookAhead(0)=='(')
      {
        cpp_tokent tk2, tk3;

        if(lex.get_token(tk2)!='(')
          return false;

        exprt exp;
        if(!rCommaExpression(exp))
          return false;

        if(lex.get_token(tk3)!=')')
          return false;

        attr.add(ID_size, exp);
      }

      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_MODE:
    {
      cpp_tokent tk2, tk3;

      if(lex.get_token(tk2)!='(')
        return false;

      irept name;
      if(!rName(name))
        return false;

      if(lex.get_token(tk3)!=')')
        return false;

      typet attr(ID_gcc_attribute_mode);
      set_location(attr, tk);
      attr.set(ID_size, to_cpp_name(name).get_base_name());
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_GNU_INLINE:
    {
      typet attr(ID_static);
      set_location(attr, tk);
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_WEAK:
    {
      typet attr(ID_weak);
      set_location(attr, tk);
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_ALIAS:
    {
      cpp_tokent tk2, tk3, tk4;

      if(lex.get_token(tk2)!='(')
        return false;

      if(!rString(tk3))
        return false;

      if(lex.get_token(tk4)!=')')
        return false;

      typet attr(ID_alias);
      set_location(attr, tk);
      attr.move_to_sub(tk3.data);
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_SECTION:
    {
      cpp_tokent tk2, tk3, tk4;

      if(lex.get_token(tk2)!='(')
        return false;

      if(!rString(tk3))
        return false;

      if(lex.get_token(tk4)!=')')
        return false;

      typet attr(ID_section);
      set_location(attr, tk);
      attr.move_to_sub(tk3.data);
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_NORETURN:
    {
      typet attr(ID_noreturn);
      set_location(attr, tk);
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_CONSTRUCTOR:
    {
      typet attr(ID_constructor);
      set_location(attr, tk);
      merge_types(attr, t);
      break;
    }

  case TOK_GCC_ATTRIBUTE_DESTRUCTOR:
    {
      typet attr(ID_destructor);
      set_location(attr, tk);
      merge_types(attr, t);
      break;
    }

    case TOK_GCC_ATTRIBUTE_USING_IF_EXISTS:
    {
      typet attr(irep_idt{"using_if_exists"});
      set_location(attr, tk);
      merge_types(attr, t);
      break;
    }

  case ',':
    if(lex.LookAhead(0)==')')
      // the scanner ignored an attribute
      return true;
    break;

  default:
    return false;
  }

  if(lex.LookAhead(0)==')')
    return true;

  return rGCCAttribute(t);
}

bool Parser::optAttribute(typet &t)
{
  // C++11 [dcl.attr] (A.6): attribute-specifier-seq is zero or more
  // attribute-specifiers.
  for(;;)
  {
    const int kind = lex.LookAhead(0);
    if(kind == TOK_GCC_ATTRIBUTE)
    {
      lex.get_token();

      if(!rGCCAttribute(t))
        return false;
    }
    else if(kind == TOK_NO_UNIQUE_ADDRESS || kind == TOK_MSC_NO_UNIQUE_ADDRESS)
    {
      // N5008 [dcl.attr.nouniqueaddr]/1: the non-static data member is a
      // potentially-overlapping subobject.  The scanner skips the
      // attribute-specifiers, reporting only this attribute (and Visual
      // Studio's spelling of it, [[msvc::no_unique_address]]).
      cpp_tokent tk;
      lex.get_token(tk);
      typet attr{
        kind == TOK_NO_UNIQUE_ADDRESS ? irep_idt{"no_unique_address"}
                                      : irep_idt{"msvc_no_unique_address"}};
      set_location(attr, tk);
      merge_types(attr, t);
    }
    else
      break;
  }

  if(lex.LookAhead(0)!='[' ||
     lex.LookAhead(1)!='[')
    return true;

  lex.get_token();
  lex.get_token();

  for(;;)
  {
    cpp_tokent tk;
    lex.get_token(tk);

    switch(tk.kind)
    {
    case ']':
      if(lex.LookAhead(0) != ']')
        return false;
      lex.get_token();
      return true;

    case TOK_NORETURN:
      {
        typet attr(ID_noreturn);
        set_location(attr, tk);
        merge_types(attr, t);
        break;
      }

      case TOK_NODISCARD:
      {
        typet attr(ID_nodiscard);
        set_location(attr, tk);
        merge_types(attr, t);
        break;
      }

    default:
      // Skip unknown attributes. GCC, Clang, Visual Studio merely
      // warn when they see an attribute that they don't recognize.
      if(is_identifier(tk.kind) && lex.LookAhead(0) == TOK_SCOPE)
      {
        // scoped attribute like clang::something or _Clang::__lifetimebound__
        // Consume scope::name tokens
        while(lex.LookAhead(0) == TOK_SCOPE)
        {
          lex.get_token(tk); // ::
          if(
            is_identifier(lex.LookAhead(0)) ||
            lex.LookAhead(0) == TOK_GCC_ATTRIBUTE)
            lex.get_token(tk); // name
        }
        // Optionally followed by (argument-list)
        if(lex.LookAhead(0) == '(')
        {
          int depth = 0;
          do
          {
            lex.get_token(tk);
            if(tk.kind == '(')
              depth++;
            else if(tk.kind == ')')
              depth--;
          } while(depth > 0);
        }
      }
      else if(is_identifier(tk.kind))
      {
        // simple attribute like maybe_unused, carries_dependency, etc.
        // Optionally followed by (argument-list)
        if(lex.LookAhead(0) == '(')
        {
          // Skip the argument list
          int depth = 0;
          do
          {
            lex.get_token(tk);
            if(tk.kind == '(')
              depth++;
            else if(tk.kind == ')')
              depth--;
          } while(depth > 0);
        }
      }
      else
        return false;
    }
  }
}

/*
  simple.type.specifier (integral types)              [dcl.type.simple]
  : (CHAR | CHAR16_T | CHAR32_T | WCHAR_T | INT | SHORT | LONG
     | SIGNED | UNSIGNED | FLOAT | DOUBLE | VOID | BOOL | COMPLEX)+
  | class.specifier
  | enum.specifier

  C++11 [dcl.type.simple] (A.6).  Note: if editing this, see also
  isTypeSpecifier().
*/
bool Parser::optIntegralTypeOrClassSpec(typet &p)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ')
            << "Parser::optIntegralTypeOrClassSpec 0\n";
#endif // DEBUG

  // This makes no sense, but is used in Visual Studio header files.
  // A `typename' that starts a typename-specifier (`typename A::B', a name
  // follows) is left to rName, which records it: the terminal name is then
  // in a type-only context (N5008 [temp.res.general]/4.1).
  if(
    lex.LookAhead(0) == TOK_TYPENAME && !is_identifier(lex.LookAhead(1)) &&
    lex.LookAhead(1) != TOK_SCOPE)
  {
    cpp_tokent tk;
    lex.get_token(tk);
  }

  bool is_integral=false;
  p.make_nil();

  int t;

  for(;;)
  {
    t=lex.LookAhead(0);

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::optIntegralTypeOrClassSpec 1\n";
#endif // DEBUG

    irep_idt type_id;

    switch(t)
    {
    case TOK_CHAR: type_id=ID_char; break;
    case TOK_CHAR16_T: type_id=ID_char16_t; break;
    case TOK_CHAR32_T: type_id=ID_char32_t; break;
    case TOK_CHAR8_T:
      type_id = ID_char8_t;
      break;
    case TOK_INT: type_id=ID_int; break;
    case TOK_SHORT: type_id=ID_short; break;
    case TOK_LONG: type_id=ID_long; break;
    case TOK_SIGNED: type_id=ID_signed; break;
    case TOK_WCHAR_T: type_id=ID_wchar_t; break;
    case TOK_COMPLEX: type_id=ID_complex; break;
    case TOK_UNSIGNED: type_id=ID_unsigned; break;
    case TOK_FLOAT: type_id=ID_float; break;
    case TOK_DOUBLE: type_id=ID_double; break;
    case TOK_VOID: type_id=ID_void; break;
    case TOK_INT8: type_id=ID_int8; break;
    case TOK_INT16: type_id=ID_int16; break;
    case TOK_INT32: type_id=ID_int32; break;
    case TOK_INT64: type_id=ID_int64; break;
    case TOK_GCC_INT128: type_id=ID_gcc_int128; break;
    case TOK_GCC_FLOAT16:
      type_id = ID_gcc_float16;
      break;
    case TOK_GCC_FLOAT80: type_id=ID_gcc_float80; break;
    case TOK_GCC_FLOAT128: type_id=ID_gcc_float128; break;
    case TOK_GCC_FLOAT32:
      type_id = ID_gcc_float32;
      break;
    case TOK_GCC_FLOAT32X:
      type_id = ID_gcc_float32x;
      break;
    case TOK_GCC_FLOAT64:
      type_id = ID_gcc_float64;
      break;
    case TOK_GCC_FLOAT64X:
      type_id = ID_gcc_float64x;
      break;
    case TOK_BOOL:
      type_id = ID_c_bool;
      break;
    case TOK_CPROVER_BOOL: type_id=ID_proper_bool; break;
    case TOK_AUTO: type_id = ID_auto; break;
    default: type_id=irep_idt();
    }

    if(!type_id.empty())
    {
      cpp_tokent tk;
      typet kw;
      lex.get_token(tk);
      kw=typet(type_id);
      set_location(kw, tk);

      merge_types(kw, p);

      is_integral=true;
    }
    else
      break;
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ')
            << "Parser::optIntegralTypeOrClassSpec 2\n";
#endif // DEBUG

  if(is_integral)
    return true;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ')
            << "Parser::optIntegralTypeOrClassSpec 3\n";
#endif // DEBUG

  if(t==TOK_CLASS || t==TOK_STRUCT || t==TOK_UNION || t==TOK_INTERFACE)
    return rClassSpec(p);
  else if(t==TOK_ENUM)
    return rEnumSpec(p);
  else if(t==TOK_TYPEOF)
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::optIntegralTypeOrClassSpec 4\n";
#endif // DEBUG

    cpp_tokent typeof_tk;
    lex.get_token(typeof_tk);

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::optIntegralTypeOrClassSpec 5\n";
#endif // DEBUG

    p=typet(ID_typeof);
    set_location(p, typeof_tk);

    cpp_tokent tk;
    if(lex.get_token(tk)!='(')
      return false;

    // the argument can be a type or an expression

    {
      typet tname;
      cpp_token_buffert::post pos=lex.Save();

      if(rTypeName(tname))
      {
        if(lex.get_token(tk)==')')
        {
          p.add(ID_type_arg).swap(tname);
          return true;
        }
      }

      lex.Restore(pos);
    }

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::optIntegralTypeOrClassSpec 6\n";
#endif // DEBUG

    exprt expr;
    if(!rCommaExpression(expr))
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::optIntegralTypeOrClassSpec 7\n";
#endif // DEBUG

    if(lex.get_token(tk)!=')')
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::optIntegralTypeOrClassSpec 8\n";
#endif // DEBUG

    p.add(ID_expr_arg).swap(expr);

    return true;
  }
  else if(t==TOK_DECLTYPE)
  {
    cpp_tokent decltype_tk;
    cpp_token_buffert::post pos = lex.Save();
    lex.get_token(decltype_tk);

    p=typet(ID_decltype);
    set_location(p, decltype_tk);

    cpp_tokent tk;
    if(lex.get_token(tk)!='(')
      return false;

    // C++14: decltype(auto)
    if(lex.LookAhead(0) == TOK_AUTO)
    {
      lex.get_token(tk);
      if(lex.get_token(tk) != ')')
        return false;
      p.set("#auto", true);
      return true;
    }

    // the argument is always an expression

    exprt expr;
    if(!rCommaExpression(expr))
      return false;

    if(lex.get_token(tk)!=')')
      return false;

    // decltype(expr)::member — let rName handle qualified access
    if(lex.LookAhead(0) == TOK_SCOPE)
    {
      lex.Restore(pos);
      p.make_nil();
      return true;
    }

    p.add(ID_expr_arg).swap(expr);

    return true;
  }
  else if(t==TOK_UNDERLYING_TYPE)
  {
    // A Visual Studio extension that returns the underlying
    // type of an enum.
    cpp_tokent underlying_type_tk;
    lex.get_token(underlying_type_tk);

    p=typet(ID_msc_underlying_type);
    set_location(p, underlying_type_tk);

    cpp_tokent tk;
    if(lex.get_token(tk)!='(')
      return false;

    // the argument is always a type

    typet tname;

    if(!rTypeName(tname))
      return false;

    if(lex.get_token(tk)!=')')
      return false;

    p.add(ID_type_arg).swap(tname);

    return true;
  }
  else if(
    t == TOK_GCC_BUILTIN_REMOVE_CV || t == TOK_GCC_BUILTIN_REMOVE_REFERENCE ||
    t == TOK_GCC_BUILTIN_REMOVE_CONST || t == TOK_GCC_BUILTIN_REMOVE_VOLATILE ||
    t == TOK_GCC_BUILTIN_REMOVE_CVREF || t == TOK_GCC_BUILTIN_REMOVE_POINTER ||
    t == TOK_GCC_BUILTIN_REMOVE_EXTENT ||
    t == TOK_GCC_BUILTIN_REMOVE_ALL_EXTENTS ||
    t == TOK_GCC_BUILTIN_ADD_LVALUE_REFERENCE ||
    t == TOK_GCC_BUILTIN_ADD_RVALUE_REFERENCE ||
    t == TOK_GCC_BUILTIN_ADD_POINTER || t == TOK_GCC_BUILTIN_MAKE_UNSIGNED ||
    t == TOK_GCC_BUILTIN_MAKE_SIGNED ||
    (is_identifier(t) && lex.LookAhead(1) == '(' &&
     is_identifier_with_text(0, "__decay")))
  {
    cpp_tokent tk;
    lex.get_token(tk);

    if(t == TOK_GCC_BUILTIN_REMOVE_CV)
      p = typet(ID_remove_cv);
    else if(t == TOK_GCC_BUILTIN_REMOVE_CONST)
      p = typet(ID_remove_const);
    else if(t == TOK_GCC_BUILTIN_REMOVE_VOLATILE)
      p = typet(ID_remove_volatile);
    else if(t == TOK_GCC_BUILTIN_REMOVE_REFERENCE)
      p = typet(ID_remove_reference);
    else if(t == TOK_GCC_BUILTIN_REMOVE_POINTER)
      p = typet(ID_remove_pointer);
    else if(t == TOK_GCC_BUILTIN_REMOVE_EXTENT)
      p = typet(ID_remove_extent);
    else if(t == TOK_GCC_BUILTIN_REMOVE_ALL_EXTENTS)
      p = typet(ID_remove_all_extents);
    else if(t == TOK_GCC_BUILTIN_ADD_LVALUE_REFERENCE)
      p = typet(ID_add_lvalue_reference);
    else if(t == TOK_GCC_BUILTIN_ADD_RVALUE_REFERENCE)
      p = typet(ID_add_rvalue_reference);
    else if(t == TOK_GCC_BUILTIN_ADD_POINTER)
      p = typet(ID_add_pointer);
    else if(t == TOK_GCC_BUILTIN_MAKE_UNSIGNED)
      p = typet(ID_make_unsigned);
    else if(t == TOK_GCC_BUILTIN_MAKE_SIGNED)
      p = typet(ID_make_signed);
    else
      p = typet(ID_remove_cvref); // __remove_cvref or __decay

    // GCC's and Clang's __decay(T) is std::decay_t<T> ([meta.trans.other]):
    // remove_cvref, plus the array-to-pointer and function-to-pointer
    // adjustments (cpp_typecheckt::typecheck_type); its operand may be a
    // function type, `__decay(int(long))'.
    const bool is_decay = tk.text == "__decay";
    if(is_decay)
      p.set(ID_C_decay, true);

    set_location(p, tk);

    if(lex.get_token(tk) != '(')
      return false;

    typet tname;
    if(is_decay ? !rTypeNameOrFunctionType(tname) : !rTypeName(tname))
      return false;

    if(lex.get_token(tk) != ')')
      return false;

    p.add(ID_type_arg).swap(tname);

    return true;
  }
  else if(
    t == TOK_ATOMIC_TYPE_SPECIFIER ||
    (is_identifier(t) && lex.LookAhead(1) == '(' &&
     [&]
     {
       cpp_tokent peek;
       lex.LookAhead(0, peek);
       return peek.data.get(ID_C_base_name) == "_Atomic";
     }()))
  {
    // C11 _Atomic(T) — parse and treat as T in C++ mode
    cpp_tokent tk;
    lex.get_token(tk);

    if(lex.get_token(tk) != '(')
      return false;

    if(!rTypeName(p))
      return false;

    if(lex.get_token(tk) != ')')
      return false;

    return true;
  }
  else
  {
    p.make_nil();
    return true;
  }
}

/// Record the exception specification \p throw_decl (see optThrowDecl) on
/// the function type \p function_type: \#C_explicit_exception_specification
/// when there is one (N5008 [except.spec]/3, /7, /9 make the specification
/// of destructors and deallocation functions implicit otherwise), and
/// \#C_noexcept when it is non-throwing ([except.spec]/2); an expression
/// other than the literals true and false is kept for typecheck_type to
/// evaluate, and until then the function is taken as non-throwing, marked
/// \#C_noexcept_unevaluated.
static void
record_exception_specification(const irept &throw_decl, typet &function_type)
{
  if(throw_decl.is_nil() || function_type.id() != ID_function_type)
    return;
  function_type.set("#C_explicit_exception_specification", true);
  if(throw_decl.id() != ID_noexcept)
    return;
  const exprt &value = static_cast<const exprt &>(throw_decl.find(ID_value));
  if(value.is_false())
    return;
  function_type.set("#C_noexcept", true);
  if(throw_decl.get_bool("#unevaluated"))
    function_type.set("#C_noexcept_unevaluated", true);
  // evaluated by typecheck_type; until then (and if that fails) taken as
  // non-throwing, as before
  if(throw_decl.find("#expression").is_not_nil())
  {
    function_type.set("#C_noexcept_unevaluated", true);
    function_type.add("#C_noexcept_expression") =
      throw_decl.find("#expression");
  }
}

/*
  parameters.and.qualifiers                           [dcl.fct]
  : '(' parameter.declaration.clause ')' cv.qualifier.seq?
    ref.qualifier? exception.specification? attribute.specifier.seq?

  Also handles member.initializers and trailing.return.type.

  function.body                                       [dcl.fct.def]
  : ctor.initializer? compound.statement
  | function.try.block
  | '=' DEFAULT ';'
  | '=' DELETE ';'

  C++11 [dcl.fct], [dcl.fct.def] (A.7)
*/
bool Parser::rConstructorDecl(
  cpp_declaratort &constructor,
  typet &type_name,
  typet &trailing_return_type)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rConstructorDecl 0\n";
#endif

  trailing_return_type.make_nil();

  constructor=cpp_declaratort(typet(ID_function_type));
  constructor.type().add_subtype().make_nil();
  constructor.name().swap(type_name);

  cpp_tokent op;
  if(lex.get_token(op)!='(')
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rConstructorDecl 1\n";
#endif

  irept &parameters=constructor.type().add(ID_parameters);

  if(lex.LookAhead(0)!=')')
    if(!rArgDeclList(parameters))
      return false;

  cpp_tokent cp;
  lex.get_token(cp);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rConstructorDecl 2\n";
#endif

  typet &cv=static_cast<typet &>(constructor.add(ID_method_qualifier));
  cv.make_nil();
  optCvQualify(cv);

  // C++11 [dcl.fct]: optional ref-qualifier (& or &&)
  if(lex.LookAhead(0) == '&')
  {
    cpp_tokent tk;
    lex.get_token(tk);
  }
  else if(lex.LookAhead(0) == TOK_ANDAND)
  {
    cpp_tokent tk;
    lex.get_token(tk);
  }

  optThrowDecl(constructor.throw_decl());
  record_exception_specification(constructor.throw_decl(), constructor.type());

  // GCC __attribute__ after noexcept
  if(lex.LookAhead(0) == TOK_GCC_ATTRIBUTE)
  {
    cpp_tokent tk;
    lex.get_token(tk);
    // consume (( ... ))
    if(lex.LookAhead(0) == '(')
    {
      lex.get_token(tk);
      int depth = 1;
      while(depth > 0)
      {
        lex.get_token(tk);
        if(tk.kind == '(')
          ++depth;
        else if(tk.kind == ')')
          --depth;
        else if(tk.kind == '\0')
          return false;
      }
    }
  }

  if(lex.LookAhead(0) == TOK_ARROW)
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rConstructorDecl 3\n";
#endif

    // C++11 trailing return type: -> trailing-type-specifier-seq
    //   abstract-declarator?
    cpp_tokent arrow;
    lex.get_token(arrow);

    if(!rTypeName(trailing_return_type))
      return false;
  }

  // C++11 virt-specifier-seq: override, final
  for(;;)
  {
    cpp_tokent virt_tk;
    if(!is_identifier(lex.LookAhead(0)))
      break;
    lex.LookAhead(0, virt_tk);
    if(virt_tk.text == "override" || virt_tk.text == "final")
      lex.get_token(virt_tk);
    else
      break;
  }

  // C++20 trailing requires clause ([dcl.decl.general]/4): recorded on the
  // constructor's declarator, as for other declarators (rDeclarator), so
  // that the constraint takes part in overload resolution
  // ([over.match.viable]/3); on parse failure fall back to skipping it.
  if(lex.LookAhead(0) == TOK_REQUIRES)
  {
    auto tr_saved = lex.Save();
    cpp_tokent tr_tk;
    lex.get_token(tr_tk);
    exprt tr_clause;
    if(rConstraintLogicalExpr(tr_clause))
    {
      const int nxt = lex.LookAhead(0);
      if(nxt == '{' || nxt == ';' || nxt == ':' || nxt == '=')
        constructor.add(ID_C_requires_clause).swap(tr_clause);
      else
        lex.Restore(tr_saved);
    }
    else
      lex.Restore(tr_saved);
  }
  if(lex.LookAhead(0) == TOK_REQUIRES)
  {
    cpp_tokent req_tk;
    lex.get_token(req_tk);
    for(;;)
    {
      if(lex.LookAhead(0) == '!')
        lex.get_token(req_tk);
      if(lex.LookAhead(0) == '(')
      {
        lex.get_token(req_tk);
        int depth = 1;
        while(depth > 0)
        {
          int t = lex.get_token(req_tk);
          if(t == '(')
            ++depth;
          else if(t == ')')
            --depth;
          else if(t == 0)
            return false;
        }
      }
      else if(lex.LookAhead(0) == TOK_REQUIRES)
      {
        lex.get_token(req_tk);
        if(lex.LookAhead(0) == '(')
        {
          lex.get_token(req_tk);
          int depth = 1;
          while(depth > 0)
          {
            int t = lex.get_token(req_tk);
            if(t == '(')
              ++depth;
            else if(t == ')')
              --depth;
            else if(t == 0)
              return false;
          }
        }
        if(lex.LookAhead(0) == '{')
        {
          lex.get_token(req_tk);
          int depth = 1;
          while(depth > 0)
          {
            int t = lex.get_token(req_tk);
            if(t == '{')
              ++depth;
            else if(t == '}')
              --depth;
            else if(t == 0)
              return false;
          }
        }
      }
      else
      {
        if(is_identifier(lex.LookAhead(0)))
        {
          irept discard;
          if(!rName(discard))
            return false;
        }
        else
        {
          lex.get_token(req_tk);
          if(lex.LookAhead(0) == '(')
          {
            lex.get_token(req_tk);
            int depth = 1;
            while(depth > 0)
            {
              int t = lex.get_token(req_tk);
              if(t == '(')
                ++depth;
              else if(t == ')')
                --depth;
              else if(t == 0)
                return false;
            }
          }
        }
      }
      if(lex.LookAhead(0) == TOK_ANDAND || lex.LookAhead(0) == TOK_OROR)
        lex.get_token(req_tk);
      else
        break;
    }
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rConstructorDecl 4\n";
#endif

  if(lex.LookAhead(0) == ':')
  {
    irept mi;

    if(rMemberInitializers(mi))
      constructor.member_initializers().swap(mi);
    else
      return false;
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rConstructorDecl 5\n";
#endif

  if(lex.LookAhead(0) == '=')
  {
    cpp_tokent eq, value;
    lex.get_token(eq);

    switch(lex.get_token(value))
    {
    case TOK_INTEGER:
    {
      constructor.value() = codet("cpp-pure-virtual");
      set_location(constructor.value(), value);
    }
    break;

    case TOK_DEFAULT: // C++0x
    {
      // N5008 [dcl.fct.def.default]; accepted before C++11 as g++ and
      // clang++ do (an extension, -Wc++11-extensions): libc++ declares
      // `exception(const exception &) _NOEXCEPT = default;' in every mode
      constructor.value() = codet(ID_default);
      set_location(constructor.value(), value);
    }
    break;

    case TOK_DELETE: // C++0x
      {
        // N5008 [dcl.fct.def.delete]; accepted before C++11 as for default
        constructor.value() = codet(ID_cpp_delete);
        set_location(constructor.value(), value);

        // C++26 = delete("message") — skip optional message
        if(lex.LookAhead(0) == '(')
        {
          cpp_tokent lp, msg, rp;
          lex.get_token(lp);
          lex.get_token(msg); // string literal
          if(lex.get_token(rp) != ')')
            return false;
        }
      }
      break;

    default:
      return false;
    }
  }
  else
    constructor.add(ID_value).make_nil();

  return true;
}

/*
  exception.specification                             [except.spec]
  : dynamic.exception.specification
  | noexcept.specification

  dynamic.exception.specification
  : THROW '(' type.id.list? ')'

  type.id.list
  : type.id '...'?
  | type.id.list ',' type.id '...'?

  noexcept.specification
  : NOEXCEPT '(' constant.expression ')'
  | NOEXCEPT

  C++11 [except.spec] (A.13)
*/
bool Parser::optThrowDecl(irept &throw_decl)
{
  cpp_tokent tk;
  int t;
  irept p=get_nil_irep();

  if(lex.LookAhead(0)==TOK_THROW)
  {
    lex.get_token(tk);
    // p=Ptree::Snoc(p, new LeafReserved(tk));

    if(lex.get_token(tk)!='(')
      return false;

    // C++11 [except.spec]/12 (removed in C++20, [diff.cpp17.except]/1):
    // `throw()' is a non-throwing exception specification, equivalent to
    // noexcept(true)
    if(lex.LookAhead(0) == ')')
    {
      lex.get_token(tk);
      throw_decl = irept(ID_noexcept);
      throw_decl.add(ID_value) = true_exprt();
      return true;
    }

    // p=Ptree::Snoc(p, new Leaf(tk));

    for(;;)
    {
      irept q;
      t=lex.LookAhead(0);
      if(t=='\0')
        return false;
      else if(t==')')
        break;
      else if(t==TOK_ELLIPSIS)
      {
        lex.get_token(tk);
      }
      else if(rName(q))
      {
        //  p=Ptree::Snoc(p, q);
      }
      else
        return false;

      if(lex.LookAhead(0)==',')
      {
        lex.get_token(tk);
        // p=Ptree::Snoc(p, new Leaf(tk));
      }
      else
        break;
    }

    if(lex.get_token(tk) != ')')
      return false;

    // p=Ptree::Snoc(p, new Leaf(tk));
    // a dynamic exception specification with types (C++11 to C++14):
    // potentially-throwing, but explicit
    p = irept(ID_throw);
  }
  else if(lex.LookAhead(0) == TOK_NOEXCEPT)
  {
    lex.get_token(tk);

    if(lex.LookAhead(0) == '(')
    {
      // noexcept(constant-expression): depth-count to handle template-ids.
      // N5008 [except.spec]/2: the constant expression is the exception
      // specification.  The literals true and false are recorded; any
      // other expression is not evaluated (#unevaluated).
      cpp_tokent op;
      lex.get_token(op);

      // keep the expression, to be evaluated when the function type is
      // type-checked (with the template arguments of an instantiation)
      {
        cpp_token_buffert::post pos = lex.Save();
        exprt expression;
        if(rExpression(expression, false) && lex.LookAhead(0) == ')')
        {
          lex.get_token(op);
          p = irept(ID_noexcept);
          if(expression.is_true() || expression.is_false())
            p.add(ID_value) = expression;
          else
            p.add("#expression") = expression;
          throw_decl = p;
          return true;
        }
        lex.Restore(pos);
      }

      int depth = 1;
      std::size_t tokens = 0;
      int first = 0;
      while(depth > 0)
      {
        int t = lex.get_token(op);
        if(t == '(')
          ++depth;
        else if(t == ')')
          --depth;
        else if(t == 0)
          return false;
        if(depth > 0)
        {
          if(tokens == 0)
            first = t;
          ++tokens;
        }
      }

      p = irept(ID_noexcept);
      if(tokens == 1 && first == TOK_FALSE)
        p.add(ID_value) = false_exprt();
      else if(tokens == 1 && first == TOK_TRUE)
        p.add(ID_value) = true_exprt();
      else
        p.set("#unevaluated", true);
    }
    else
    {
      // bare noexcept (equivalent to noexcept(true))
      p = irept(ID_noexcept);
    }
  }

  throw_decl=p;
  return true;
}

/*
  init.declarator.list                                [dcl.decl]
  : init.declarator
  | init.declarator.list ',' init.declarator

  is_statement changes the behavior of rArgDeclListOrInit().

  C++11 [dcl.decl] (A.7)
*/
bool Parser::rDeclarators(
  cpp_declarationt::declaratorst &declarators,
  bool should_be_declarator,
  bool is_statement)
{
  cpp_tokent tk;

  for(;;)
  {
    cpp_declaratort declarator;
    if(!rDeclaratorWithInit(declarator, should_be_declarator, is_statement))
      return false;

    declarators.push_back(declarator);

    if(lex.LookAhead(0)==',')
      lex.get_token(tk);
    else
      return true;
  }
}

/*
  init.declarator                                     [dcl.decl]
  : declarator initializer?

  initializer                                         [dcl.init]
  : brace.or.equal.initializer
  | '(' expression.list ')'

  brace.or.equal.initializer
  : '=' initializer.clause
  | braced.init.list

  Also handles bit-field declarations: ':' constant.expression

  C++11 [dcl.decl], [dcl.init] (A.7)
*/
bool Parser::rDeclaratorWithInit(
  cpp_declaratort &dw,
  bool should_be_declarator,
  bool is_statement)
{
  if(lex.LookAhead(0)==':')
  {
    // This is an anonymous bit field.
    cpp_tokent tk;
    lex.get_token(tk); // get :

    exprt e;
    if(!rExpression(e, false))
      return false;

    typet bit_field_type(ID_c_bit_field);
    bit_field_type.set(ID_size, e);
    bit_field_type.add_subtype().make_nil();
    set_location(bit_field_type, tk);

    dw.type() = std::move(bit_field_type);

    return true;
  }
  else
  {
    cpp_declaratort declarator;

    if(!rDeclarator(
        declarator, kDeclarator, should_be_declarator, is_statement))
      return false;

    int t=lex.LookAhead(0);
    if(t=='=')
    {
      // initializer
      cpp_tokent tk;
      lex.get_token(tk);

      if(lex.LookAhead(0)==TOK_DEFAULT) // C++0x
      {
        // accepted before C++11 as g++ and clang++ do (see rConstructorDecl)
        lex.get_token(tk);
        declarator.value()=codet(ID_default);
        set_location(declarator.value(), tk);
      }
      else if(lex.LookAhead(0)==TOK_DELETE) // C++0x
      {
        // accepted before C++11 as g++ and clang++ do (see rConstructorDecl)
        lex.get_token(tk);
        declarator.value()=codet(ID_cpp_delete);
        set_location(declarator.value(), tk);

        // C++26 = delete("message") — skip optional message
        if(lex.LookAhead(0) == '(')
        {
          cpp_tokent lp, msg, rp;
          lex.get_token(lp);
          lex.get_token(msg); // string literal
          if(lex.get_token(rp) != ')')
            return false;
        }
      }
      else
      {
        if(!rInitializeExpr(declarator.value()))
          return false;
      }
    }
    else if(t=='{')
    {
      // Possibly a C++11 list initializer;
      // or a function body.

      if(declarator.type().id()!=ID_function_type)
      {
        if(!rInitializeExpr(declarator.value()))
          return false;
        mark_direct_list_init(declarator.value());
      }
    }
    else if(t==':')
    {
      // bit field
      cpp_tokent tk;
      lex.get_token(tk); // get :

      exprt e;
      if(!rConditionalExpr(e, false))
        return false;

      typet bit_field_type(ID_c_bit_field);
      bit_field_type.set(ID_size, e);
      bit_field_type.add_subtype().make_nil();
      set_location(bit_field_type, tk);

      merge_types(bit_field_type, declarator.type());

      // C++20: bitfield with default member initializer
      // C++20: bitfield with default member initializer
      if(lex.LookAhead(0) == '=')
      {
        lex.get_token(tk);
        if(!rInitializeExpr(declarator.value()))
          return false;
      }
      else if(lex.LookAhead(0) == '{')
      {
        // C++20: brace-init default for bit-field (int x : 1 {0})
        if(!rInitializeExpr(declarator.value()))
          return false;
      }
    }

    dw.swap(declarator);
    return true;
  }
}

/* __stdcall, __fastcall, __clrcall, __cdecl

   These are Visual-Studio specific.

*/

bool Parser::rDeclaratorQualifier()
{
  int t=lex.LookAhead(0);

  // we just eat these

  while(t==TOK_STDCALL || t==TOK_FASTCALL || t==TOK_CLRCALL || t==TOK_CDECL)
  {
    cpp_tokent op;
    lex.get_token(op);
    t=lex.LookAhead(0);
  }

  return true;
}

/*
  declarator                                          [dcl.decl]
  : ptr.declarator
  | noptr.declarator parameters.and.qualifiers trailing.return.type

  ptr.declarator
  : noptr.declarator
  | ptr.operator ptr.declarator

  noptr.declarator
  : declarator.id attribute.specifier.seq?
  | noptr.declarator parameters.and.qualifiers
  | noptr.declarator '[' expression? ']' attribute.specifier.seq?
  | '(' ptr.declarator ')'

  Note: We assume that '(' declarator ')' is followed by '(' or '['.
        This is to avoid accepting a function call F(x) as a pair of
        a type F and a declarator x.  This assumption is ignored
        if should_be_declarator is true.

  Note: is_statement changes the behavior of rArgDeclListOrInit().

  C++11 [dcl.decl] (A.7)
*/

bool Parser::rDeclarator(
  cpp_declaratort &declarator,
  DeclKind kind,
  bool should_be_declarator,
  bool is_statement)
{
  int t;
  // trailing requires-clause carried to the final declarator assembly
  exprt trailing_requires = nil_exprt{};
  // a ctor-initializer following the parameters of a function declarator
  irept member_initializers{ID_nil};

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 1\n";
#endif

  // we can have one or more declarator qualifiers
  if(!rDeclaratorQualifier())
    return false;

  typet d_outer, d_inner;
  irept name;

  name.make_nil();
  d_outer.make_nil();
  d_inner.make_nil();

  if(!optPtrOperator(d_outer))
    return false;

  // we can have another sequence of declarator qualifiers
  if(!rDeclaratorQualifier())
    return false;

  if(lex.LookAhead(0) == TOK_ELLIPSIS && lex.LookAhead(1) != ')')
  {
    cpp_tokent tk;
    lex.get_token(tk);
    d_outer.set(ID_ellipsis, true);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 2\n";
#endif

  t=lex.LookAhead(0);

  // N5008 [dcl.ambig.res]/3: in a parameter-declaration-clause, a type-name
  // nested in parentheses is a simple-type-specifier, not a parenthesized
  // declarator-id -- `void f(int(C));' declares a parameter of type pointer
  // to function int(C).  So does an empty `()' or `(...)' in an abstract
  // declarator ([dcl.fct]/1: `typedef int F(int());').  The `(' then starts
  // the parameter list of a function declarator, parsed in the loop below.
  const auto parameter_list_follows = [&]()
  {
    if(kind != kArgDeclarator || d_outer.is_not_nil())
      return false;
    const int t1 = lex.LookAhead(1);
    if(t1 == ')' || t1 == TOK_ELLIPSIS)
      return true;
    if(!is_identifier(t1))
      return t1 != TOK_SCOPE && isTypeSpecifier(1);
    // a ptr-operator `(T::*p)' (pointer to member) and a qualified name are
    // a nested declarator as before
    if(lex.LookAhead(2) == TOK_SCOPE || isPtrToMember(1))
      return false;
    cpp_tokent tk;
    lex.LookAhead(1, tk);
    const new_scopet *found = lookup_id(tk.data.get(ID_C_base_name));
    return found != nullptr && (found->is_type() || found->is_template());
  };

  if(t == '(' && !parameter_list_follows())
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 3\n";
#endif

    cpp_tokent op;
    lex.get_token(op);

    cpp_declaratort declarator2;
    if(!rDeclarator(declarator2, kind, true, false))
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 4\n";
#endif

    cpp_tokent cp;

    if(lex.get_token(cp)!=')')
      return false;

    if(!should_be_declarator)
    {
      // N5008 [dcl.ambig.res], [dcl.decl]: `(` after the leading part of a
      // declarator introduces either a parenthesised (nested) declarator or a
      // function parameter-list.  When there is no leading ptr-operator
      // (d_outer nil), `T()` is a function and must be re-parsed as such
      // (backtrack) unless a postfix `(`/`[` follows (e.g. `T(*)()`).  The same
      // holds when a ptr-operator DOES precede an EMPTY `()`: `int*()` and
      // `int&()` are functions returning `int*` / `int&`, not a pointer/
      // reference grouping -- an empty parenthesised declarator would not group
      // anything.  A non-empty nested declarator (a name or ptr-operator, e.g.
      // `int*(*p)()`) is a genuine grouping and is left alone.
      const bool empty_nested =
        declarator2.name().is_nil() && declarator2.type().is_nil();
      // N5008 [stmt.ambig]/1: in a STATEMENT, `T(x);' where x is not a type
      // name is a declaration of x with a parenthesised declarator
      // ([dcl.decl.general]: `( ptr-declarator )'), not a function
      // declaration or a call -- libstdc++ 16's `__location_type
      // (__trans_tmp_3);' in _Hashtable::find.  A function declaration
      // would need x to be a type ([dcl.fct]).  Likewise `int (*p) = &i;'.
      // Only for a decl-specifier the parser KNOWS to be a type: the parser
      // records type names only, so an unknown name (a member function
      // `find(__k);' as much as a nested class declared later in the class,
      // [class.mem.general]/9.1) stays an expression here; the type checker
      // turns the latter into a declaration (typecheck_code).
      // A class name may be hidden by a function or variable of the same
      // name declared in the same scope ([basic.lookup.general]/4, `struct
      // foo x; void foo(struct foo *); ... foo(&x);' in C code), which the
      // parser's type-only scopes cannot see: for a CLASS name accept only
      // a bare-name nested declarator (`T(x)'), leaving `T(&x)' / `T(*p)'
      // an expression -- for such a name the type checker decides.
      const bool named_object_in_statement =
        is_statement && decl_specifier_is_known_type && !empty_nested &&
        declarator2.name().is_not_nil() &&
        !nested_declarator_names_a_type(declarator2.name()) &&
        (!decl_specifier_is_class_name || declarator2.type().is_nil());
      if(
        (kind == kDeclarator || kind == kCastDeclarator) &&
        (d_outer.is_nil() || empty_nested) && !named_object_in_statement)
      {
        t=lex.LookAhead(0);
        if(t!='[' && t!='(')
          return false;
      }
    }

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 5\n";
#endif

    d_inner.swap(declarator2.type());
    name.swap(declarator2.name());
    // N5008 [stmt.ambig]/1: `T(x)(y);' is a declaration only if T is a
    // type-name, which for a template-id `f<A>' whose template-name the
    // parser does not know only the type checker can tell; record the
    // parentheses around the declarator-id for it
    // (cpp_typecheckt::declaration_statement_is_expression)
    if(d_inner.is_nil() && name.is_not_nil())
      name.set("#parenthesized_declarator_id", true);
  }
  else if(
    kind != kCastDeclarator &&
    (kind == kDeclarator || is_identifier(t) || t == TOK_SCOPE))
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 6\n";
#endif

    // if this is an argument declarator, "int (*)()" is valid.
    if(!rName(name))
      return false;
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 7\n";
#endif

  exprt init_args(static_cast<const exprt &>(get_nil_irep()));
  // const...
  typet method_qualifier(static_cast<const typet &>(get_nil_irep()));

  for(;;)
  {
    t=lex.LookAhead(0);
    if(t=='(') // function
    {
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 8\n";
#endif

      cpp_tokent op, cp;
      exprt args;
      bool is_args=true;

      lex.get_token(op);

      if(lex.LookAhead(0)==')')
        args.clear();
      else
        if(!rArgDeclListOrInit(args, is_args, is_statement))
          return false;

      if(lex.get_token(cp)!=')')
        return false;

      if(is_args)
      {
        typet function_type(ID_function_type);
        function_type.add_subtype().swap(d_outer);
        function_type.add(ID_parameters).swap(args);

        // C++23 deducing this: check if first parameter has
        // explicit_this
        {
          const auto &params = function_type.find(ID_parameters).get_sub();
          if(!params.empty() && params.front().get_bool("explicit_this"))
          {
            function_type.set("explicit_this", true);
          }
        }

        // cv-qualifiers and ref-qualifier go on the function type
        // before it's nested into the declarator
        {
          typet cv_tmp;
          cv_tmp.make_nil();
          optCvQualify(cv_tmp);
          if(cv_tmp.is_not_nil())
            merge_types(cv_tmp, method_qualifier);
        }

        // C++11 [dcl.fct]: optional ref-qualifier (& or &&)
        if(lex.LookAhead(0) == '&')
        {
          cpp_tokent rq;
          lex.get_token(rq);
          function_type.set(ID_C_ref_qualifier, "&");
        }
        else if(lex.LookAhead(0) == TOK_ANDAND)
        {
          cpp_tokent rq;
          lex.get_token(rq);
          function_type.set(ID_C_ref_qualifier, "&&");
        }

        // make this subtype of d_inner
        make_subtype(function_type, d_inner);
        d_outer.swap(d_inner);
      }
      else
      {
        init_args.swap(args);
        // loop should end here
      }

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 9\n";
#endif

      irept throw_decl;
      optThrowDecl(throw_decl);

      // C++17: store noexcept as annotation on the function type.
      // Uses #C_noexcept (comment prefix) so it doesn't affect type
      // equality but is used by cpp_type2name for template specialization
      // naming.
      if(throw_decl.is_not_nil())
      {
        typet *p = &d_outer;
        while(p->id() != ID_function_type && p->has_subtype())
          p = &p->add_subtype();
        record_exception_specification(throw_decl, *p);
      }

      // GCC __attribute__ after noexcept
      if(lex.LookAhead(0) == TOK_GCC_ATTRIBUTE)
      {
        cpp_tokent tk;
        lex.get_token(tk);
        if(lex.LookAhead(0) == '(')
        {
          lex.get_token(tk);
          int depth = 1;
          while(depth > 0)
          {
            lex.get_token(tk);
            if(tk.kind == '(')
              ++depth;
            else if(tk.kind == ')')
              --depth;
            else if(tk.kind == '\0')
              return false;
          }
        }
      }

      if(lex.LookAhead(0)==TOK_ARROW)
      {
#ifdef DEBUG
        std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 10\n";
#endif

        // C++11 trailing return type, but we already have
        // a return type. We should report this as an error.
        cpp_tokent arrow;
        lex.get_token(arrow);

        // C++11 trailing return type: -> trailing-type-specifier-seq
        //   abstract-declarator?
        typet return_type;
        if(!rTypeName(return_type))
          return false;

        if(d_outer.add_subtype().is_not_nil())
          return false;

        d_outer.add_subtype().swap(return_type);
        // distinguishes `auto f() -> T` from `auto *f()`, whose
        // ptr-operator also sits in the function type's subtype (see the
        // trailing-return handling in rIntegralDeclaration)
        d_outer.set(ID_C_trailing_return_type, true);
      }

      // C++11 virt-specifier-seq: override, final
      for(;;)
      {
        cpp_tokent virt_tk;
        if(!is_identifier(lex.LookAhead(0)))
          break;
        lex.LookAhead(0, virt_tk);
        if(virt_tk.text == "override" || virt_tk.text == "final")
          lex.get_token(virt_tk);
        else
          break;
      }

      // C++20 trailing requires clause ([dcl.decl.general]/4): part of
      // the declarator; its constraint-expression is associated with
      // the declaration exactly like a template-head clause
      // ([temp.constr.decl]/3).  Parse the restricted [temp.pre]
      // grammar and record it on the declarator; the satisfaction
      // check reads it alongside the template-head clause.  On parse
      // failure fall back to the historical skip.
      if(lex.LookAhead(0) == TOK_REQUIRES)
      {
        auto tr_saved = lex.Save();
        cpp_tokent tr_tk;
        lex.get_token(tr_tk);
        exprt tr_clause;
        if(rConstraintLogicalExpr(tr_clause))
        {
          const int nxt = lex.LookAhead(0);
          if(nxt == '{' || nxt == ';' || nxt == ',' || nxt == ')')
          {
            trailing_requires.swap(tr_clause);
            goto trailing_requires_done;
          }
        }
        lex.Restore(tr_saved);
      }

      // C++20 trailing requires clause: skip
      if(lex.LookAhead(0) == TOK_REQUIRES)
      {
        cpp_tokent req_tk;
        lex.get_token(req_tk);
        // requires-clause: skip all constraint expressions
        for(;;)
        {
          if(lex.LookAhead(0) == '!')
            lex.get_token(req_tk);
          if(lex.LookAhead(0) == '(')
          {
            // Parenthesized sub-expression: depth-count
            lex.get_token(req_tk);
            int depth = 1;
            while(depth > 0)
            {
              int t = lex.get_token(req_tk);
              if(t == '(')
                ++depth;
              else if(t == ')')
                --depth;
              else if(t == 0)
                return false;
            }
          }
          else if(lex.LookAhead(0) == TOK_REQUIRES)
          {
            // requires-expression: requires(...) { ... }
            lex.get_token(req_tk);
            if(lex.LookAhead(0) == '(')
            {
              lex.get_token(req_tk);
              int depth = 1;
              while(depth > 0)
              {
                int t = lex.get_token(req_tk);
                if(t == '(')
                  ++depth;
                else if(t == ')')
                  --depth;
                else if(t == 0)
                  return false;
              }
            }
            if(lex.LookAhead(0) == '{')
            {
              lex.get_token(req_tk);
              int depth = 1;
              while(depth > 0)
              {
                int t = lex.get_token(req_tk);
                if(t == '{')
                  ++depth;
                else if(t == '}')
                  --depth;
                else if(t == 0)
                  return false;
              }
            }
          }
          else
          {
            if(is_identifier(lex.LookAhead(0)))
            {
              irept discard;
              if(!rName(discard))
                return false;
            }
            else
            {
              lex.get_token(req_tk);
              if(lex.LookAhead(0) == '(')
              {
                lex.get_token(req_tk);
                int depth = 1;
                while(depth > 0)
                {
                  int t = lex.get_token(req_tk);
                  if(t == '(')
                    ++depth;
                  else if(t == ')')
                    --depth;
                  else if(t == 0)
                    return false;
                }
              }
            }
          }
          if(lex.LookAhead(0) == TOK_ANDAND || lex.LookAhead(0) == TOK_OROR)
            lex.get_token(req_tk);
          else
            break;
        }
      }
    trailing_requires_done:
    {
    }

      if(lex.LookAhead(0) == ':')
      {
#ifdef DEBUG
        std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 11\n";
#endif

        // N5008 [dcl.fct.def.general]/4: a ctor-initializer is used only in
        // a constructor, which rConstructorDecl parses.  Keep it on the
        // declarator, so that the type checker rejects it on any other
        // function (move_member_initializers); dropping it here made CBMC
        // accept `void f() : x(1) {}'.
        if(!rMemberInitializers(member_initializers))
          return false;
      }

      break; // "T f(int)(char)" is invalid.
    }
    else if(t=='[')         // array
    {
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 12\n";
#endif

      cpp_tokent ob, cb;
      exprt expr;
      lex.get_token(ob);
      if(lex.LookAhead(0)==']')
        expr.make_nil();
      else
        if(!rCommaExpression(expr))
          return false;

      if(lex.get_token(cb)!=']')
        return false;

      // N5008 [dcl.type.pack.index]/1: `T...[N]' (a typedef-name naming a
      // pack, `...', then a subscript) is a pack-index-specifier, not an
      // array declarator; mark it so the N-th element can be selected once
      // the pack is known
      const bool pack_index = d_outer.id() == ID_nil && name.is_nil() &&
                              d_outer.get_bool(ID_ellipsis) &&
                              expr.is_not_nil();
      if(pack_index)
        d_outer.remove(ID_ellipsis);

      std::list<typet> tl;
      tl.push_back(d_outer);
      while(tl.back().id() == ID_array)
      {
        tl.push_back(tl.back().add_subtype());
      }

      array_typet array_type(tl.back(), expr);
      if(pack_index)
        array_type.set(ID_C_pack_index, true);
      tl.pop_back();
      d_outer.swap(array_type);
      while(!tl.empty())
      {
        tl.back().add_subtype().swap(d_outer);
        d_outer.swap(tl.back());
        tl.pop_back();
      }
    }
    else
      break;
  }

  // N5008 [dcl.meaning.general]/8 + [dcl.array]: in `T (D)[N]` the
  // parenthesized declarator D applies ON TOP of the array type --
  // `int (&r)[3]` declares a reference to an array of 3 ints and
  // `int (*p)[3]` a pointer to such an array.  The inner declarator was
  // parsed into d_inner but composed only by the FUNCTION postfix
  // branch above; for arrays it was silently dropped, so `int (&r)[3]`
  // became a plain `int r[3]` (wrong code: the "reference" copied), and
  // `int (*p)[3] = &arr` failed to convert.
  if(d_inner.is_not_nil() && d_outer.id() == ID_array)
  {
    make_subtype(d_outer, d_inner);
    d_outer.swap(d_inner);
    d_inner.make_nil();
  }
  // ... and with no postfix at all (`int (*p) = &i;', [dcl.decl.general]
  // `( ptr-declarator )'), the parenthesised declarator IS the declarator
  else if(d_inner.is_not_nil() && d_outer.is_nil())
  {
    d_outer.swap(d_inner);
    d_inner.make_nil();
  }

  // Trailing cv-qualifiers / GNU attributes on the declarator (`long m
  // __attribute__((packed, aligned(2)))'): d_outer now holds attribute
  // nodes only -- a single node, or a merged_type of several -- and no
  // place for the declaration's base type.  cpp_declaratort::merge_type
  // fills the type chain's NIL leaf with the base type, and for a
  // merged_type continues with its LAST subtype; without a nil leaf the
  // base type was hung below the last attribute (`packed{long}') and the
  // conversion lost it (`long' became `int': size 4).  Give every
  // attribute-only d_outer a nil leaf.
  optCvQualify(d_outer);
  if(d_outer.is_not_nil() && !d_outer.has_subtypes())
  {
    merged_typet merged_type;
    merged_type.move_to_subtypes(d_outer);
    typet nil;
    nil.make_nil();
    merged_type.move_to_sub(nil);
    d_outer.swap(merged_type);
  }
  else if(d_outer.id() == ID_merged_type)
  {
    auto &sub = to_type_with_subtypes(d_outer).subtypes();
    if(!sub.empty() && !sub.back().is_nil() && !sub.back().has_subtypes())
    {
      typet nil;
      nil.make_nil();
      sub.push_back(nil);
    }
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rDeclarator2 13\n";
#endif

  declarator=cpp_declaratort();

  declarator.name().swap(name);

  if(init_args.is_not_nil())
    declarator.init_args().swap(init_args);

  if(method_qualifier.is_not_nil())
    declarator.method_qualifier().swap(method_qualifier);

  if(trailing_requires.is_not_nil())
    declarator.add(ID_C_requires_clause).swap(trailing_requires);

  if(member_initializers.is_not_nil())
    declarator.member_initializers().swap(member_initializers);

  declarator.type().swap(d_outer);

  return true;
}

/*
  ptr.operator                                        [dcl.decl]
  : '*' attribute.specifier.seq? cv.qualifier.seq?
  | '&' attribute.specifier.seq?
  | '&&' attribute.specifier.seq?
  | nested.name.specifier '*' attribute.specifier.seq? cv.qualifier.seq?

  Also handles Apple's block pointer extension ('^').

  C++11 [dcl.decl] (A.7)
*/
bool Parser::optPtrOperator(typet &ptrs)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::optPtrOperator 1\n";
#endif // DEBUG

  // N5008 [dcl.ptr]/1: in `T * cv1 * cv2 D' the first `*' (with cv1) is
  // the innermost pointer -- `int *const *q' declares q as a pointer to a
  // const pointer to int.  The list is folded from its back (innermost) to
  // its front, so a ptr-operator read later goes in front; with push_back
  // the qualifiers ended up on the wrong pointer and `++q' was rejected
  // ("'q' is constant").
  std::list<typet> t_list;

  for(;;)
  {
    int t=lex.LookAhead(0);

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::optPtrOperator 2 " << t
              << '\n';
#endif

    if(t=='*')
    {
      typet op(ID_frontend_pointer); // width gets set during conversion
      cpp_tokent tk;
      lex.get_token(tk);
      set_location(op, tk);

      typet cv;
      cv.make_nil();
      optCvQualify(cv); // the qualifier is for the pointer
      if(cv.is_not_nil())
        merge_types(cv, op);

      t_list.push_front(op);
    }
    else if(t=='^')
    {
      // this is an Apple extension called 'block pointer' or 'closure pointer'
      typet op(ID_block_pointer);
      cpp_tokent tk;
      lex.get_token(tk);
      set_location(op, tk);

      typet cv;
      cv.make_nil();
      optCvQualify(cv); // the qualifier is for the pointer
      if(cv.is_not_nil())
        merge_types(cv, op);

      t_list.push_front(op);
    }
    else if(isPtrToMember(0))
    {
      typet op;
      if(!rPtrToMember(op))
        return false;

      typet cv;
      cv.make_nil();
      optCvQualify(cv); // the qualifier is for the pointer
      if(cv.is_not_nil())
      {
        merge_types(op, cv);
        t_list.push_front(cv);
      }
      else
        t_list.push_front(op);
    }
    else
      break;
  }

  {
    int t=lex.LookAhead(0);

    if(t=='&')
    {
      cpp_tokent tk;
      lex.get_token(tk);
      typet op(ID_frontend_pointer); // width gets set during conversion
      op.set(ID_C_reference, true);
      set_location(op, tk);
      // GCC/Clang extension: a reference may carry a restrict-qualifier
      // (`T & __restrict`).  N5008 [dcl.ref]/1 forbids cv-qualified
      // references, so `const`/`volatile` are not accepted here; but
      // `__restrict` on a reference is an aliasing hint that GCC and Clang
      // accept (libstdc++ uses it, e.g. `__class_type_info::__do_upcast`'s
      // `__upcast_result& __restrict` parameter in <cxxabi.h>).  Consume and
      // ignore it -- restrict has no bearing on verification semantics.
      while(lex.LookAhead(0) == TOK_RESTRICT)
      {
        cpp_tokent restrict_tk;
        lex.get_token(restrict_tk);
      }
      t_list.push_front(op);
    }
    else if(t==TOK_ANDAND) // &&, these are C++0x rvalue refs
    {
      cpp_tokent tk;
      lex.get_token(tk);
      typet op(ID_frontend_pointer); // width gets set during conversion
      op.set(ID_C_reference, true);
      op.set(ID_C_rvalue_reference, true);
      set_location(op, tk);
      // See the `&` case above: accept and ignore a GCC/Clang `__restrict`
      // qualifier on the reference.
      while(lex.LookAhead(0) == TOK_RESTRICT)
      {
        cpp_tokent restrict_tk;
        lex.get_token(restrict_tk);
      }
      t_list.push_front(op);
    }
  }

  for(std::list<typet>::reverse_iterator
      it=t_list.rbegin();
      it!=t_list.rend();
      it++)
  {
    if(it->id()==ID_merged_type)
    {
      auto &merged_type = to_merged_type(*it);
      merged_type.last_type().add_subtype().swap(ptrs);
    }
    else
    {
      DATA_INVARIANT(it->is_not_nil(), "must not be nil");
      it->add_subtype().swap(ptrs);
    }

    ptrs.swap(*it);
  }

  return true;
}

/*
  ctor.initializer                                    [class.base.init]
  : ':' mem.initializer.list

  mem.initializer.list
  : mem.initializer '...'?
  | mem.initializer ',' mem.initializer.list '...'?

  C++11 [class.base.init] (A.10)
*/
bool Parser::rMemberInitializers(irept &init)
{
  cpp_tokent tk;

  if(lex.get_token(tk)!=':')
    return false;

  init=irept(ID_member_initializers);
  set_location(init, tk);

  exprt m;
  if(!rMemberInit(m))
    return false;

  init.move_to_sub(m);

  while(lex.LookAhead(0)==',')
  {
    lex.get_token(tk);
    if(!rMemberInit(m))
      return false;

    init.move_to_sub(m);
  }

  return true;
}

/*
  mem.initializer                                     [class.base.init]
  : mem.initializer.id '(' expression.list? ')'
  | mem.initializer.id braced.init.list

  mem.initializer.id
  : class.or.decltype
  | identifier

  C++11 [class.base.init] (A.10)
*/
bool Parser::rMemberInit(exprt &init)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rMemberInit 1\n";
#endif

  irept name;

  if(!rName(name))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rMemberInit 2\n";
#endif

  init=codet(ID_member_initializer);
  init.add(ID_member).swap(name);

  cpp_tokent tk1, tk2;
  lex.get_token(tk1);
  set_location(init, tk1);

  if(tk1.kind == '{')
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rMemberInit 3\n";
#endif
    // braced-init-list: the '{' was already consumed
    // parse initializer-clause (',' initializer-clause)* ','? '}'
    if(lex.LookAhead(0) == '}')
    {
      // N5008 [dcl.init.list]/3.5, 3.11: `member{}` VALUE-initializes;
      // record it so an empty operand list is distinguishable from a
      // synthesized default-initialization entry.
      init.set("#value_init", true);
    }
    if(lex.LookAhead(0) != '}')
    {
      // N5008 [class.base.init]/7: a braced-init-list list-initializes the
      // member ([over.match.list]); the typechecker needs to know the
      // clauses were braced (an initializer-list constructor takes them as
      // one list)
      init.set(ID_C_braced_init, true);
      for(;;)
      {
        exprt exp;
        if(!rInitializeExpr(exp))
          return false;

        // C++11: pack expansion in braced member initializer
        if(lex.LookAhead(0) == TOK_ELLIPSIS)
        {
          lex.get_token(tk2);
          exp.set(ID_ellipsis, true);
        }

        init.add_to_operands(std::move(exp));
        if(lex.LookAhead(0) == ',')
        {
          lex.get_token(tk2);
          if(lex.LookAhead(0) == '}')
            break; // trailing comma
        }
        else
          break;
      }
    }
    if(lex.get_token(tk2) != '}')
      return false;
  }
  else if(tk1.kind == '(' && lex.LookAhead(0) == '{')
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rMemberInit 3b\n";
#endif
    // A parenthesized argument list whose first argument is a
    // braced-init-list, e.g. `m({a, b}, t)`.  N5008 [class.base.init]/1 +
    // [dcl.init.list]: each argument of the list may itself be a
    // braced-init-list.  rFunctionArguments parses a comma-separated list of
    // initializer-clauses (each via rInitializeExpr, which accepts a leading
    // `{`), so it handles a leading braced-init-list followed by further
    // arguments.  (Previously only a single braced-init-list argument was
    // accepted here, so `m({a, b}, t)` -- e.g. refined_string_exprt's
    // `: struct_exprt({_length, _content}, type)` -- failed to parse.)
    exprt args;

    if(!rFunctionArguments(args))
      return false;

    init.operands().swap(args.operands());
    // each braced-init-list here is ONE argument ([dcl.init.general]/16.6.2)
    init.set(ID_C_paren_init, true);

    if(lex.get_token(tk2) != ')')
      return false;
  }
  else
  {
    if(tk1.kind!='(')
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rMemberInit 4\n";
#endif

    exprt args;

    if(!rFunctionArguments(args))
      return false;

    init.operands().swap(args.operands());

    // read closing parenthesis
    if(lex.get_token(tk2)!=')')
      return false;

    // N5008 [dcl.init.general]/16.4: `member()` VALUE-initializes.
    if(init.operands().empty())
      init.set("#value_init", true);
    // a parenthesized expression-list ([class.base.init]/7): before C++20
    // it initializes a class only by a constructor (C++17
    // [dcl.init]/17.6.2), unlike a braced-init-list or the initializers the
    // type checker synthesizes
    else
      init.set(ID_C_paren_init, true);
  }

  if(lex.LookAhead(0)==TOK_ELLIPSIS)
  {
    lex.get_token();

    // N5008 [class.base.init] grammar: a mem-initializer may be a pack
    // expansion (`leaf<T>(u)...`, expanding in lockstep with a
    // base-specifier pack per [temp.variadic]/9); record it for
    // instantiation-time expansion (expand_member_initializer_packs).
    init.set(ID_ellipsis, true);
  }

  return true;
}

/*
  qualified.id                                        [expr.prim]
  : nested.name.specifier TEMPLATE? unqualified.id

  nested.name.specifier
  : '::'
  | type.name '::'
  | namespace.name '::'
  | decltype.specifier '::'
  | nested.name.specifier identifier '::'
  | nested.name.specifier TEMPLATE? simple.template.id '::'

  unqualified.id
  : identifier template.args?
  | '~' identifier
  | OPERATOR operator.name template.args?

  This function is used for declarator names (not expressions).
  It always regards '<' as the beginning of template arguments.

  C++11 [expr.prim] (A.4)
*/
/// N5008 [temp.pre] grammar: a requires-clause is a
/// constraint-logical-or-expression whose primaries are restricted to
/// primary-expressions -- in practice concept-ids (template-ids over
/// concepts), bool literals, parenthesized constraint-expressions and
/// their !/&&/|| combinations.  The general rConditionalExpr cannot
/// parse a multi-argument concept-id here (it reads the '<' as
/// less-than, [temp.names]/3.2 requires recognising the concept), so
/// parse the restricted grammar directly with rName, which does
/// consume template argument lists for known templates.
/// N5008 [temp.pre]/1: after `template-head requires-clause` comes the
/// declaration.  Whether \p token can begin it: a decl-specifier
/// ([dcl.spec.general]), an attribute-specifier ([dcl.attr.grammar]: `[[` or
/// a GNU `__attribute__`), a `template` / `using` / class-key, or a name.
/// The requires-clause parse is accepted only when the next token is such a
/// start, since the clause parser may have swallowed too much.  libc++ marks
/// every function `[[nodiscard]] __attribute__((__visibility__("hidden")))
/// ...` -- the GNU attribute was not on the list, so the requires-clauses of
/// its customization-point objects (ranges::iter_move, ranges::begin) fell
/// back to an atom count and all their `operator()` overloads were kept.
bool Parser::starts_declaration_after_requires_clause(int token)
{
  switch(token)
  {
  case TOK_TEMPLATE:
  case TOK_USING:
  case TOK_STRUCT:
  case TOK_CLASS:
  case TOK_UNION:
  case TOK_ENUM:
  case TOK_VOID:
  case TOK_INT:
  case TOK_CHAR:
  case TOK_SHORT:
  case TOK_LONG:
  case TOK_FLOAT:
  case TOK_DOUBLE:
  case TOK_BOOL:
  case TOK_SIGNED:
  case TOK_UNSIGNED:
  case TOK_AUTO:
  case TOK_CONSTEXPR:
  case TOK_CONSTEVAL:
  case TOK_CONSTINIT:
  case TOK_STATIC:
  case TOK_INLINE:
  case TOK_EXTERN:
  case TOK_FRIEND:
  case TOK_VIRTUAL:
  case TOK_EXPLICIT:
  case TOK_TYPEDEF:
  case TOK_TYPENAME:
  case TOK_CONST:
  case TOK_VOLATILE:
  case TOK_MUTABLE:
  case TOK_THREAD_LOCAL:
  case TOK_REGISTER:
  case TOK_DECLTYPE:
  case TOK_WCHAR_T:
  case TOK_CHAR8_T:
  case TOK_CHAR16_T:
  case TOK_CHAR32_T:
  case TOK_INT8:
  case TOK_INT16:
  case TOK_INT32:
  case TOK_INT64:
  case TOK_GCC_INT128:
  case TOK_GCC_FLOAT128:
  case TOK_TYPEOF:
  case TOK_ALIGNAS:
  case TOK_GCC_ATTRIBUTE:
  case TOK_MSC_DECLSPEC:
  case TOK_OPERATOR:
  case '[': // [[attribute]]
  case '~': // destructor
    return true;
  default:
    return is_identifier(token);
  }
}

bool Parser::rConstraintLogicalExpr(exprt &expr)
{
  // constraint-logical-and ('||' constraint-logical-and)*
  std::function<bool(exprt &)> parse_atom = [this, &parse_atom](exprt &atom)
  {
    // `!' (not part of the [temp.pre] grammar, accepted leniently) binds to
    // the next primary expression only: `!requires { ... } && C<T>' is
    // `(!requires { ... }) && C<T>'
    if(lex.LookAhead(0) == '!')
    {
      cpp_tokent tk;
      lex.get_token(tk);
      exprt sub;
      if(!parse_atom(sub))
        return false;
      atom = exprt(ID_not);
      atom.add_to_operands(std::move(sub));
      return true;
    }
    if(lex.LookAhead(0) == '(')
    {
      cpp_tokent tk;
      lex.get_token(tk);
      exprt sub;
      // N5008 [temp.pre]: a primary-expression -- `( expression )' holds ANY
      // expression (`requires (_S_assignable<const _T1&, const _T2&>())',
      // libstdc++'s C++20 std::pair assignment operators; `(sizeof(T) > 0)')
      // -- not only the restricted constraint grammar.
      const auto inner_saved = lex.Save();
      if(!rConstraintLogicalExpr(sub) || lex.LookAhead(0) != ')')
      {
        lex.Restore(inner_saved);
        if(!rCommaExpression(sub))
          return false;
      }
      if(lex.LookAhead(0) != ')')
        return false;
      lex.get_token(tk);
      atom = std::move(sub);
      return true;
    }
    if(lex.LookAhead(0) == TOK_TRUE || lex.LookAhead(0) == TOK_FALSE)
    {
      cpp_tokent tk;
      lex.get_token(tk);
      atom = tk.kind == TOK_TRUE ? static_cast<exprt>(true_exprt())
                                 : static_cast<exprt>(false_exprt());
      return true;
    }
    // N5008 [temp.pre]/1, [expr.prim.req]: a requires-expression is a
    // primary-expression (`requires requires(const T &x) { x.ok(); }',
    // libc++'s view_interface::operator bool)
    if(lex.LookAhead(0) == TOK_REQUIRES)
      return rPrimaryExpr(atom);
    irept name;
    if(!rName(name))
      return false;
    atom = static_cast<const exprt &>(static_cast<const irept &>(name));
    return true;
  };

  exprt lhs;
  if(!parse_atom(lhs))
    return false;
  for(;;)
  {
    const int next = lex.LookAhead(0);
    if(next != TOK_ANDAND && next != TOK_OROR)
      break;
    cpp_tokent tk;
    lex.get_token(tk);
    exprt rhs;
    if(!parse_atom(rhs))
      return false;
    exprt combined(next == TOK_ANDAND ? ID_and : ID_or);
    combined.add_to_operands(std::move(lhs));
    combined.add_to_operands(std::move(rhs));
    lhs = std::move(combined);
  }
  expr = std::move(lhs);
  return true;
}

bool Parser::rName(irept &name)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rName 0\n";
#endif

  name=cpp_namet();
  irept::subt &components=name.get_sub();

  if(lex.LookAhead(0)==TOK_TYPENAME)
  {
    cpp_tokent tk;
    lex.get_token(tk);
    name.set(ID_typename, true);
  }

  {
    cpp_tokent tk;
    lex.LookAhead(0, tk);
    set_location(name, tk);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rName 1\n";
#endif

  bool template_keyword_seen = false;

  for(;;)
  {
    cpp_tokent tk;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rName 2 "
              << lex.LookAhead(0) << '\n';
#endif

    switch(lex.LookAhead(0))
    {
    case TOK_TEMPLATE:
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rName 3\n";
#endif
      lex.get_token(tk);
      template_keyword_seen = true;
      // Skip template token, next will be identifier
      if(!is_identifier(lex.LookAhead(0)) && lex.LookAhead(0) != TOK_OPERATOR)
        return false;
      break;

    case '<':
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rName 4\n";
#endif
      {
        // Check if the previous identifier could be a template.
        // Per C++11 [temp.names]/4, a name followed by '<' is a
        // template-id only if name lookup finds a template.
        // For dependent qualified names (e.g., T::member where T is
        // a template parameter), the 'template' keyword is required
        // to treat '<' as a template bracket.
        // N5008 [temp.names]/3.4 with [temp.res.general]/4.1: the terminal
        // name of a typename-specifier is in a type-only context, so a `<'
        // after it starts a template-argument-list without the `template'
        // keyword (`typename traits<A>::rebind<int>', P1787, accepted by
        // GCC).
        const bool type_only_context = name.get_bool(ID_typename);
        if(!template_keyword_seen && !type_only_context && !components.empty())
        {
          const irept &last = components.back();
          if(last.id() == ID_name)
          {
            irep_idt id = last.get(ID_identifier);
            if(!id.empty())
            {
              new_scopet *found = lookup_id(id);
              if(found != nullptr && !found->is_type() && !found->is_template())
                return true;

              // For qualified names (A::B<), check whether the
              // qualifier is dependent.  Only then treat '<' as
              // less-than per [temp.names]/3.
              if(found == nullptr)
              {
                for(std::size_t i = components.size(); i >= 2; --i)
                {
                  if(components[i - 1].id() != ID_scope_resolution)
                    continue;

                  // Qualifier is a template-id (e.g., Wrapper<T>::)
                  // — likely dependent on template parameters.
                  // Only treat as dependent if the template args
                  // contain template parameters; concrete
                  // instantiations like Outer<int>:: are not
                  // dependent.
                  if(i >= 2 && components[i - 2].id() == ID_template_args)
                  {
                    const irept &targs = components[i - 2].find(ID_arguments);
                    bool has_dependent_arg = false;
                    for(const auto &arg : targs.get_sub())
                    {
                      irep_idt aid;
                      if(arg.id() == ID_name)
                        aid = arg.get(ID_identifier);
                      else if(arg.id() == ID_cpp_name)
                      {
                        if(!arg.get_sub().empty())
                          aid = arg.get_sub().front().get(ID_identifier);
                      }
                      else if(arg.id() == ID_type || arg.id() == ID_ambiguous)
                      {
                        // Type template argument: check if the type
                        // is a template parameter name.
                        const irept &t = arg.find(ID_type);
                        if(t.id() == ID_cpp_name && !t.get_sub().empty())
                          aid = t.get_sub().front().get(ID_identifier);
                        else if(
                          t.id() == ID_merged_type && !t.get_sub().empty())
                        {
                          const irept &first = t.get_sub().front();
                          if(
                            first.id() == ID_cpp_name &&
                            !first.get_sub().empty())
                            aid = first.get_sub().front().get(ID_identifier);
                        }
                      }
                      if(!aid.empty())
                      {
                        new_scopet *afound = lookup_id(aid);
                        if(
                          afound != nullptr &&
                          afound->kind ==
                            new_scopet::kindt::TYPE_TEMPLATE_PARAMETER)
                        {
                          has_dependent_arg = true;
                          break;
                        }
                      }
                    }
                    if(has_dependent_arg)
                    {
                      // N5008 [temp.dep.type]/1,5 + [temp.names]/3: a
                      // member of the CURRENT INSTANTIATION named in a
                      // nested-name-specifier is found by lookup in the
                      // class template, so `Outer<T, N, W>::reference<E>::
                      // on_write` (the out-of-class definition of a member
                      // of a nested member class template, two-level
                      // `template<...> template<...>` header;
                      // user-reported) needs no `template` keyword: `<`
                      // opens template arguments.  The parser does not
                      // model class-template member scopes, so decide
                      // tentatively: if `<...>` parses as a template
                      // argument list AND is followed by `::`, it is a
                      // template-id component (a less-than expression can
                      // never be followed by `::` inside a name).
                      auto saved_pos = lex.Save();
                      irept probe_args;
                      const bool is_template_id = rTemplateArgs(probe_args) &&
                                                  lex.LookAhead(0) == TOK_SCOPE;
                      lex.Restore(saved_pos);
                      if(!is_template_id)
                        return true;
                    }
                    // Concrete instantiation — fall through to
                    // try parsing '<' as template args.
                    break;
                  }

                  // Qualifier is a simple name
                  if(components[i - 2].id() == ID_name)
                  {
                    irep_idt qid = components[i - 2].get(ID_identifier);
                    new_scopet *qfound = lookup_id(qid);
                    if(
                      qfound != nullptr &&
                      qfound->kind ==
                        new_scopet::kindt::TYPE_TEMPLATE_PARAMETER)
                    {
                      return true;
                    }
                  }
                  break;
                }
              }
            }
          }
        }

        irept args;
        if(!rTemplateArgs(args))
          return false;

        components.push_back(irept(ID_template_args));
        components.back().add(ID_arguments).swap(args);

        template_keyword_seen = false;

        // done unless scope is next
        if(lex.LookAhead(0)!=TOK_SCOPE)
          return true;
      }
      break;

    case TOK_GCC_IDENTIFIER:
    case TOK_MSC_IDENTIFIER:
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rName 5\n";
#endif
      lex.get_token(tk);
      components.push_back(cpp_namet::namet(tk.data.get(ID_C_base_name)));
      set_location(components.back(), tk);

      {
        int t=lex.LookAhead(0);
        // done unless scope or template args is next
        if(t!=TOK_SCOPE && t!='<')
          return true;
      }
      break;

    case TOK_SCOPE:
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rName 6\n";
#endif
      lex.get_token(tk);
      components.push_back(irept(ID_scope_resolution));
      set_location(components.back(), tk);
      break;

    case '~':
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rName 7\n";
#endif
      lex.get_token(tk);

      // identifier must be next
      if(!is_identifier(lex.LookAhead(0)))
        return false;

      components.push_back(irept("~"));
      set_location(components.back(), tk);
      break;

    case TOK_OPERATOR:
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rName 8\n";
#endif
      lex.get_token(tk);
      {
        components.push_back(irept(ID_operator));
        set_location(components.back(), tk);

        components.push_back(irept());

        if(!rOperatorName(components.back()))
          return false;
      }

      // done unless template args are next
      if(lex.LookAhead(0) != '<')
        return true;
      break;

    case TOK_DECLTYPE:
      // C++11: decltype(expr)::member
      lex.get_token(tk);
      {
        components.push_back(typet{ID_decltype});
        set_location(components.back(), tk);

        if(lex.get_token(tk) != '(')
          return false;

        exprt expr;
        if(!rCommaExpression(expr))
          return false;

        if(lex.get_token(tk) != ')')
          return false;

        components.back().add(ID_expr_arg).swap(expr);

        if(lex.LookAhead(0) != TOK_SCOPE)
          return true;
      }
      break;

    default:
      return false;
    }
  }
}

/*
  operator.function.id                                [over.oper]
  : OPERATOR operator

  operator: one of
    new  delete  new[]  delete[]
    +  -  *  /  %  ^  &  |  ~
    !  =  <  >  +=  -=  *=  /=  %=
    ^=  &=  |=  <<  >>  >>=  <<=  ==  !=
    <=  >=  &&  ||  ++  --  ,  ->*  ->
    ()  []

  Also handles conversion-function-id (cast operator).

  C++11 [over.oper] (A.11)
*/

bool Parser::rOperatorName(irept &name)
{
  cpp_tokent tk;

  int t=lex.LookAhead(0);

  irep_idt operator_id;

  switch(t)
  {
  case '+':
  case '-':
  case '*':
  case '/':
  case '%':
  case '^':
  case '&':
  case '|':
  case '~':
  case '!':
  case '=':
  case '<':
  case '>':
  case ',':
    operator_id = std::string(1, static_cast<char>(t));
    break;

  case TOK_MULTASSIGN: operator_id="*="; break;
  case TOK_DIVASSIGN: operator_id="/="; break;
  case TOK_MODASSIGN: operator_id="%="; break;
  case TOK_PLUSASSIGN: operator_id="+="; break;
  case TOK_MINUSASSIGN: operator_id="-="; break;
  case TOK_SHLASSIGN: operator_id="<<="; break;
  case TOK_SHRASSIGN: operator_id=">>="; break;
  case TOK_ANDASSIGN: operator_id="&="; break;
  case TOK_XORASSIGN: operator_id="^="; break;
  case TOK_ORASSIGN: operator_id="|="; break;
  case TOK_SHIFTLEFT: operator_id="<<"; break;
  case TOK_SHIFTRIGHT: operator_id=">>"; break;
  case TOK_EQ: operator_id="=="; break;
  case TOK_NE: operator_id="!="; break;
  case TOK_LE: operator_id="<="; break;
  case TOK_GE: operator_id=">="; break;
  case TOK_SPACESHIP:
    operator_id = "<=>";
    break;
  case TOK_ANDAND: operator_id="&&"; break;
  case TOK_OROR: operator_id="||"; break;
  case TOK_INCR: operator_id="++"; break;
  case TOK_DECR: operator_id="--"; break;
  case TOK_DOTPM: operator_id=".*"; break;
  case TOK_ARROWPM: operator_id="->*"; break;
  case TOK_ARROW: operator_id="->"; break;

  case TOK_NEW:
  case TOK_DELETE:
    {
      lex.get_token(tk);

      if(lex.LookAhead(0)!='[')
      {
        name=irept(t==TOK_NEW?ID_cpp_new:ID_cpp_delete);
        set_location(name, tk);
      }
      else
      {
        name=irept(t==TOK_NEW?ID_cpp_new_array:ID_cpp_delete_array);
        set_location(name, tk);

        lex.get_token(tk);

        if(lex.get_token(tk)!=']')
          return false;
      }
    }
    return true;

  case '(':
    lex.get_token(tk);
    name=irept("()");
    set_location(name, tk);
    return lex.get_token(tk)==')';

  case '[':
    lex.get_token(tk);
    name=irept("[]");
    set_location(name, tk);
    return lex.get_token(tk)==']';

  default:
    // C++11: user-defined literal operator: operator "" suffix
    if(t == TOK_STRING)
    {
      lex.get_token(tk);
      // N5008 [over.literal]/1: the literal-operator-id is a
      // user-defined-string-literal (`operator""_x', the scanner records its
      // ud-suffix) or the empty string literal followed by the suffix
      // identifier.  Standard library UDL operators may use keyword-like
      // names (e.g., operator""if for complex literals).
      std::string suffix_name = tk.data.get_string(ID_C_ud_suffix);
      int next = lex.LookAhead(0);
      if(suffix_name.empty() && (is_identifier(next) || next == TOK_IF))
      {
        cpp_tokent suffix_tk;
        lex.get_token(suffix_tk);
        if(next == TOK_IF)
          suffix_name = "if";
        else
          suffix_name = suffix_tk.data.get_string(ID_C_base_name);
      }
      if(suffix_name.empty())
        return false;
      name = irept("\"\"" + suffix_name);
      set_location(name, tk);
      return true;
    }
    return rCastOperatorName(name);
  }

  DATA_INVARIANT(!operator_id.empty(), "operator id missing");
  lex.get_token(tk);
  name=irept(operator_id);
  set_location(name, tk);

  return true;
}

/*
  conversion.function.id                              [class.conv.fct]
  : OPERATOR conversion.type.id

  conversion.type.id
  : type.specifier.seq conversion.declarator?

  conversion.declarator
  : ptr.operator conversion.declarator?

  C++11 [class.conv.fct] (A.10)
*/

bool Parser::rCastOperatorName(irept &name)
{
  typet cv1, cv2, type_name, ptr;

  cv1.make_nil();
  cv2.make_nil();
  type_name.make_nil();
  ptr.make_nil();

  if(!optCvQualify(cv1))
    return false;

  if(!optIntegralTypeOrClassSpec(type_name))
    return false;

  if(type_name.is_nil())
  {
    if(!rName(type_name))
      return false;
  }

  merge_types(cv1, type_name);

  if(!optCvQualify(cv2))
    return false;

  if(!optPtrOperator(ptr))
    return false;

  make_subtype(type_name, ptr);
  merge_types(cv2, ptr);
  name = ptr;

  return true;
}

/*
  ptr.to.member (nested.name.specifier '*')           [dcl.mptr]
  : '::'? (identifier template.args? '::')+ '*'

  C++11 [dcl.mptr] (A.7)
*/
bool Parser::rPtrToMember(irept &ptr_to_mem)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rPtrToMember 0\n";
#endif

  typet ptm(ID_frontend_pointer); // width gets set during conversion
  irept &name = ptm.add(ID_to_member);
  name=cpp_namet();
  irept::subt &components=name.get_sub();

  {
    cpp_tokent tk;
    lex.LookAhead(0, tk);
    set_location(name, tk);
  }

  bool loop_cond = true;
  while(loop_cond)
  {
    cpp_tokent tk;

    switch(lex.LookAhead(0))
    {
    case TOK_TEMPLATE:
      lex.get_token(tk);
      // Skip template token, next will be identifier
      if(!is_identifier(lex.LookAhead(0)) && lex.LookAhead(0) != TOK_OPERATOR)
        return false;
      break;

    case '<':
    {
      irept args;
      if(!rTemplateArgs(args))
        return false;

      components.push_back(irept(ID_template_args));
      components.back().add(ID_arguments).swap(args);

      if(lex.LookAhead(0) != TOK_SCOPE)
        return false;

      break;
    }

    case TOK_GCC_IDENTIFIER:
    case TOK_MSC_IDENTIFIER:
    {
      lex.get_token(tk);
      components.push_back(cpp_namet::namet(tk.data.get(ID_C_base_name)));
      set_location(components.back(), tk);

      int t = lex.LookAhead(0);
      if(t != TOK_SCOPE && t != '<')
        return false;

      break;
    }

    case TOK_SCOPE:
      lex.get_token(tk);
      components.push_back(irept(ID_scope_resolution));
      set_location(components.back(), tk);

      // done if next token is '*'
      if(lex.LookAhead(0) == '*')
      {
        lex.get_token(tk);
        ptr_to_mem.swap(ptm);

#ifdef DEBUG
        std::cout << std::string(__indent, ' ') << "Parser::rPtrToMember 1\n";
#endif

        return true;
      }

      if(!is_identifier(lex.LookAhead(0)))
        return false;

      break;

    default:
      return false;
    }
  }
  return false;
}

/*
  template.argument.list                              [temp.names]
  : template.argument '...'?
  | template.argument.list ',' template.argument '...'?

  template.argument
  : type.id
  | constant.expression
  | id.expression

  C++11 [temp.names] (A.12)
*/
bool Parser::rTemplateArgs(irept &template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rTemplateArgs 0\n";
#endif

  cpp_tokent tk1;

  if(lex.get_token(tk1)!='<')
    return false;

  set_location(template_args, tk1);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') <<  "Parser::rTemplateArgs 1\n";
#endif

  // in case of Foo<>
  if(lex.LookAhead(0)=='>')
  {
    cpp_tokent tk2;
    lex.get_token(tk2);
    return true;
  }

  // C++11: Foo<> where >> is scanned as shift-right
  if(lex.LookAhead(0) == TOK_SHIFTRIGHT)
  {
    // split >> into > > (undone by a Restore before this point)
    lex.split_shift_right();
    lex.get_token();
    DATA_INVARIANT(lex.LookAhead(0) == '>', "should be >");
    return true;
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') <<  "Parser::rTemplateArgs 2\n";
#endif

  for(;;)
  {
    exprt exp;
    cpp_token_buffert::post pos=lex.Save();

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') <<  "Parser::rTemplateArgs 3\n";
#endif

    typet a;

    // C++20: Type{args} in template arguments (class NTTP brace init)
    {
      cpp_token_buffert::post brace_pos = lex.Save();
      if(rTypeNameOrFunctionType(a) && lex.LookAhead(0) == '{')
      {
        cpp_tokent brace_tk;
        lex.LookAhead(0, brace_tk);
        exprt init;
        if(rInitializeExpr(init))
        {
          exp = exprt("explicit-constructor-call");
          exp.type().swap(a);
          exp.add_to_operands(std::move(init));
          set_location(exp, brace_tk);
          goto template_arg_done;
        }
      }
      lex.Restore(brace_pos);
      a.make_nil();
    }

    // C++ standard [expr.unary.noexcept]: noexcept(expr) is always
    // an expression (prvalue of type bool), never a type.
    // Parse it directly as an expression in template argument context.
    if(lex.LookAhead(0) == TOK_NOEXCEPT)
    {
      if(!rConditionalExpr(exp, true))
        return false;
      if(lex.LookAhead(0) == TOK_ELLIPSIS)
      {
        lex.get_token(tk1);
        exp.set(ID_ellipsis, true);
      }
      goto template_arg_done;
    }

    // try type name first
    if(rTypeNameOrFunctionType(a) &&
       ((lex.LookAhead(0) == '>' || lex.LookAhead(0) == ',' ||
         lex.LookAhead(0)==TOK_SHIFTRIGHT) ||
        (lex.LookAhead(0)==TOK_ELLIPSIS &&
         (lex.LookAhead(1) == '>' ||
          lex.LookAhead(1)==TOK_SHIFTRIGHT)))
        )
    {
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') <<  "Parser::rTemplateArgs 4\n";
#endif

      // ok
      exp=exprt(ID_type);
      exp.add_source_location()=a.source_location();
      exp.type().swap(a);

      // Check if this could also be an expression (ambiguity).
      // Skip the expensive re-parse for compound types that are
      // unambiguously types (e.g., template instantiations like
      // vector<int>). Qualified names with :: are NOT skipped
      // because Foo<T>::value could be a static member (expression).
      bool is_unambiguous_type = false;
      {
        const typet &parsed_type = exp.type();
        if(parsed_type.id() == ID_merged_type)
          is_unambiguous_type = true;
        else if(parsed_type.id() == ID_cpp_name)
        {
          const auto &sub = parsed_type.get_sub();
          bool has_template_args = false;
          bool has_scope = false;
          for(const auto &s : sub)
          {
            if(s.id() == ID_template_args)
              has_template_args = true;
            if(s.id() == ID_scope_resolution)
              has_scope = true;
          }
          // Template instantiation without :: is unambiguously a type.
          // With ::, it could be Foo<T>::value (expression).
          if(has_template_args && !has_scope)
            is_unambiguous_type = true;
        }
      }

      if(!is_unambiguous_type)
      {
        // but could also be an expr
        lex.Restore(pos);
        exprt tmp;
        if(rConditionalExpr(tmp, true))
          exp.id(ID_ambiguous);
        lex.Restore(pos);
        rTypeNameOrFunctionType(a);
      }

      if(lex.LookAhead(0)==TOK_ELLIPSIS)
      {
        lex.get_token(tk1);
        exp.set(ID_ellipsis, true);
      }
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') <<  "Parser::rTemplateArgs 4.2\n";
#endif
    }
    else
    {
      // parsing failed, try expression
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') <<  "Parser::rTemplateArgs 5\n";
#endif

      lex.Restore(pos);


      if(!rConditionalExpr(exp, true))
        return false;

      if(lex.LookAhead(0)==TOK_ELLIPSIS)
      {
        lex.get_token(tk1);
        exp.set(ID_ellipsis, true);
      }
    }

  template_arg_done:

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') <<  "Parser::rTemplateArgs 6\n";
#endif

    // Pack expansion ellipsis after template argument
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk1);
      exp.set(ID_ellipsis, true);
    }

    template_args.get_sub().push_back(irept(irep_idt()));
    template_args.get_sub().back().swap(exp);

    pos=lex.Save();
    cpp_tokent tk2;
    switch(lex.get_token(tk2))
    {
    case '>':
      return true;

    case ',':
      break;

    case TOK_SHIFTRIGHT: // turn >> into > >
      lex.Restore(pos);
      lex.split_shift_right();
      lex.get_token();
      DATA_INVARIANT(lex.LookAhead(0) == '>', "should be >");
      return true;

    default:
      return false;
    }
  }
}

/*
  arg.decl.list.or.init
    : arg.decl.list
    | function.arguments

  This rule accepts function.arguments to parse declarations like:
        Point p(1, 3);
  "(1, 3)" is arg.decl.list.or.init.

  If maybe_init is true, we first examine whether tokens construct
  function.arguments.  This ordering is significant if tokens are
        Point p(s, t);
  s and t can be type names or variable names.
*/
bool Parser::rArgDeclListOrInit(
  exprt &arglist,
  bool &is_args,
  bool maybe_init)
{
  cpp_token_buffert::post pos=lex.Save();
  if(maybe_init)
  {
    // N5008 [dcl.ambig.res]/1: what can be a parameter-declaration-clause is
    // one.  A list that begins with a name the parser knows as a type (a
    // typedef, class or type template parameter) followed by what can only
    // continue a parameter declaration is the parameters of a function
    // declarator, not an initializer: `int (*p)(A) = f;' with `using A =
    // long' declared p as an int * initialized from A.
    cpp_tokent first;
    if(is_identifier(lex.LookAhead(0, first)))
    {
      const new_scopet *entry = lookup_id(first.data.get(ID_C_base_name));
      const int next = lex.LookAhead(1);
      if(
        entry != nullptr &&
        (entry->kind == new_scopet::kindt::TYPEDEF ||
         entry->kind == new_scopet::kindt::TAG ||
         entry->kind == new_scopet::kindt::TYPE_TEMPLATE_PARAMETER) &&
        (next == ')' || next == ',' || next == '*' || next == '&' ||
         next == TOK_ANDAND || next == '[' || is_identifier(next)))
      {
        if(rArgDeclList(arglist) && lex.LookAhead(0) == ')')
        {
          is_args = true;
          return true;
        }
        lex.Restore(pos);
        arglist.clear();
      }
    }

    if(rFunctionArguments(arglist))
      if(lex.LookAhead(0)==')')
      {
        is_args=false;
        // encode.Clear();
        return true;
      }

    lex.Restore(pos);
    return(is_args=rArgDeclList(arglist));
  }
  else
  {
    is_args = rArgDeclList(arglist);

    if(is_args)
      return true;
    else
    {
      lex.Restore(pos);
      // encode.Clear();
      return rFunctionArguments(arglist);
    }
  }
}

/*
  parameter.declaration.clause                        [dcl.fct]
  : parameter.declaration.list? '...'?
  | parameter.declaration.list ',' '...'

  parameter.declaration.list
  : parameter.declaration
  | parameter.declaration.list ',' parameter.declaration

  C++11 [dcl.fct] (A.7)
*/
bool Parser::rArgDeclList(irept &arglist)
{
  irept list;

  list.clear();
  for(;;)
  {
    cpp_declarationt declaration;

    int t=lex.LookAhead(0);
    if(t==')')
      break;
    else if(t==TOK_ELLIPSIS)
    {
      cpp_tokent tk;
      lex.get_token(tk);
      list.get_sub().push_back(irept(ID_ellipsis));
      break;
    }
    else if(rArgDeclaration(declaration))
    {
      cpp_tokent tk;

      list.get_sub().push_back(irept(irep_idt()));
      list.get_sub().back().swap(declaration);
      if(lex.LookAhead(0) == TOK_ELLIPSIS)
      {
        lex.get_token(tk);
        // [temp.variadic]/2,6.1: a `...` immediately following a parameter
        // declaration with no separating comma -- e.g. `f(Args...)` -- is a
        // function parameter pack, not a C-style variadic ellipsis (which is
        // written with a preceding comma, `f(T, ...)`, or alone, `f(...)`).
        // Mark the parameter's declarator as a pack expansion so it is
        // expanded to its elements during instantiation, rather than pushing a
        // separate `...` parameter that read_function_type would turn into a
        // spurious C-style ellipsis on the function type.  This is restricted
        // to a parameter whose type is a (dependent) cpp_name -- the form a
        // parameter pack takes -- so a genuine comma-less C variadic such as
        // `f(int...)` keeps its ellipsis.
        cpp_declarationt &decl =
          to_cpp_declaration(static_cast<exprt &>(list.get_sub().back()));
        if(!decl.declarators().empty() && decl.type().id() == ID_cpp_name)
          decl.declarators().front().set_has_ellipsis();
        else
          list.get_sub().push_back(irept(ID_ellipsis));
      }

      t = lex.LookAhead(0);
      if(t == ',')
        lex.get_token(tk);
      else if(t!=')' && t!=TOK_ELLIPSIS)
        return false;
    }
    else
    {
      arglist.clear();
      return false;
    }
  }

  arglist.swap(list);

  return true;
}

/*
  parameter.declaration                               [dcl.fct]
  : attribute.specifier.seq? decl.specifier.seq declarator
  | attribute.specifier.seq? decl.specifier.seq declarator
      '=' initializer.clause
  | attribute.specifier.seq? decl.specifier.seq abstract.declarator?
  | attribute.specifier.seq? decl.specifier.seq abstract.declarator?
    '=' initializer.clause

  C++11 [dcl.fct] (A.7)
*/
bool Parser::rArgDeclaration(cpp_declarationt &declaration)
{
  typet header;
  cpp_tokent tk;
  bool is_explicit_this = false;

  // C++11 [dcl.attr.grammar]: attributes may appear before a
  // parameter declaration (e.g., [[_Clang::__lifetimebound__]]).
  // Skip them.
  typet discard_attr;
  if(!optAttribute(discard_attr))
    return false;

  switch(lex.LookAhead(0))
  {
  case TOK_REGISTER:
    lex.get_token(tk);
    header=typet(ID_register);
    break;

  // C++23 deducing this: skip 'this' keyword in parameter
  case TOK_THIS:
    lex.get_token(tk);
    header.make_nil();
    is_explicit_this = true;
    break;

  default:
    header.make_nil();
    break;
  }

  if(!rTypeSpecifier(declaration.type(), true))
    return false;

  cpp_declaratort arg_declarator;

  if(!rDeclarator(arg_declarator, kArgDeclarator, true, false))
    return false;

  arg_declarator.set_is_parameter(true);

  declaration.declarators().push_back(arg_declarator);

  if(is_explicit_this)
    declaration.set("explicit_this", true);

  int t=lex.LookAhead(0);
  if(t=='=')
  {
    lex.get_token(tk);
    if(!rInitializeExpr(declaration.declarators().back().value()))
      return false;
  }

  return true;
}

/*
  initializer.clause                                  [dcl.init]
  : assignment.expression
  | braced.init.list

  initializer.list
  : initializer.clause '...'?
  | initializer.list ',' initializer.clause '...'?

  braced.init.list
  : '{' initializer.list ','? '}'
  | '{' '}'

  C++11 [dcl.init] (A.7)
*/
/// N5008 [dcl.init.list]/1: `T x{...}`, `T{...}` and `new T{...}` are
/// DIRECT-list-initialization, where explicit constructors are candidates
/// ([over.match.list]/1 excludes them from being chosen only in
/// copy-list-initialization).  The type checker cannot tell the two forms
/// apart from the braced list alone, so the parser marks the direct form.
void Parser::mark_direct_list_init(exprt &expr)
{
  if(expr.id() == ID_initializer_list)
    expr.set(ID_C_direct_list_init, true);
}

bool Parser::rInitializeExpr(exprt &expr)
{
  if(lex.LookAhead(0)!='{')
    return rExpression(expr, false);

  // we want { initialize_expr, ... }

  cpp_tokent tk;
  lex.get_token(tk);

  exprt e;

  expr.id(ID_initializer_list);
  set_location(expr, tk);

  int t = lex.LookAhead(0);
  bool ends_with_comma = false;

  while(t != '}')
  {
    exprt tmp;
    ends_with_comma = false;

    // Visual C++'s `__if_exists' group of elements
    if(t == TOK_MSC_IF_EXISTS || t == TOK_MSC_IF_NOT_EXISTS)
    {
      if(!rMSC_if_existsInitializer(expr, ends_with_comma))
        return false;
      t = lex.LookAhead(0);
      continue;
    }

    // C++20 designated initializer `.member = expr` / `.member{expr}`
    // ([dcl.init.aggr]/3), and GNU's array designator `[index] = expr`
    // (accepted by g++ and clang++ in C++ mode; user-reported
    // `static constexpr uint8_t sz[3] = { [0] = 1, [1] = 8, [2] = 1 }`),
    // including chained designators (`[i].m`, `[i][j]`).  The designator
    // list is built in the C front end's shape -- ID_member entries with
    // #component_name, ID_index entries with the index operand -- so the
    // shared do_initializer machinery handles both.  A leading `[` is only
    // a designator when it is not the start of a lambda: the brackets must
    // not be empty, and after the closing `]` a designator continues with
    // `=`, `.` or `[` -- never `{`, which is a lambda's body
    // (libc++ <format>'s `__handles_{[] { ... }()...}`).
    bool is_designator = false;
    if(
      t == '.' && is_identifier(lex.LookAhead(1)) &&
      (lex.LookAhead(2) == '=' || lex.LookAhead(2) == '{' ||
       lex.LookAhead(2) == '.' || lex.LookAhead(2) == '['))
    {
      is_designator = true;
    }
    else if(t == '[')
    {
      // scan to the matching ']' and inspect the following token
      std::size_t depth = 0;
      for(std::size_t i = 0;; ++i)
      {
        const int la = lex.LookAhead(i);
        if(la == '[')
          ++depth;
        else if(la == ']')
        {
          if(--depth == 0)
          {
            const int after = lex.LookAhead(i + 1);
            is_designator =
              i > 1 && (after == '=' || after == '.' || after == '[');
            break;
          }
        }
        else if(la == '\0' || la == ';' || la == '}')
          break;
      }
    }

    if(is_designator)
    {
      cpp_tokent first_tk;
      exprt designator;
      for(;;)
      {
        const int d = lex.LookAhead(0);
        if(d == '.' && is_identifier(lex.LookAhead(1)))
        {
          cpp_tokent dot_tk, name_tk;
          lex.get_token(dot_tk);
          lex.get_token(name_tk);
          if(designator.operands().empty())
            first_tk = dot_tk;
          exprt member(ID_member);
          member.set(ID_component_name, name_tk.data.get(ID_C_base_name));
          designator.add_to_operands(std::move(member));
        }
        else if(d == '[')
        {
          cpp_tokent lb_tk;
          lex.get_token(lb_tk);
          if(designator.operands().empty())
            first_tk = lb_tk;
          exprt index_expr;
          if(!rCommaExpression(index_expr))
            return false;
          if(lex.get_token(tk) != ']')
            return false;
          exprt index(ID_index);
          index.add_to_operands(std::move(index_expr));
          designator.add_to_operands(std::move(index));
        }
        else
          break;
      }

      if(lex.LookAhead(0) == '=')
      {
        cpp_tokent eq_tk;
        lex.get_token(eq_tk);
      }

      if(!rInitializeExpr(tmp))
      {
        if(!SyntaxError())
          return false;
        SkipTo('}');
        lex.get_token(tk);
        return true;
      }

      exprt desig(ID_designated_initializer);
      set_location(desig, first_tk);
      desig.add(ID_designator).swap(designator);
      desig.add_to_operands(std::move(tmp));
      expr.add_to_operands(std::move(desig));
    }
    else if(!rInitializeExpr(tmp))
    {
      if(!SyntaxError())
        return false; // too many errors

      SkipTo('}');
      lex.get_token(tk);
      return true; // error recovery
    }
    else
    {
      expr.add_to_operands(std::move(tmp));
    }

    // C++11: pack expansion in initializer list
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk);
      expr.operands().back().set(ID_ellipsis, true);
    }

    t = lex.LookAhead(0);
    if(t == '}')
    {
      // done!
    }
    else if(t == ',')
    {
      lex.get_token(tk);
      t = lex.LookAhead(0);
      ends_with_comma = t == '}';
    }
    else
    {
      if(!SyntaxError())
        return false; // too many errors

      SkipTo('}');
      lex.get_token(tk);
      return true; // error recovery
    }
  }

  lex.get_token(tk);

  braced_initializer_list_ends_with_comma = ends_with_comma;
  return true;
}

/*
  Visual C++ (and clang++ -fms-extensions), in a braced.init.list:
  __if_exists ( id.expression ) braced.init.list
  __if_not_exists ( id.expression ) braced.init.list
*/
/// Parse an `__if_exists' or `__if_not_exists' group of elements of the
/// braced initializer list \p list, and a comma that follows it, and add the
/// group to the operands of \p list.  The elements of the group belong to
/// the list if the name is declared (`__if_not_exists': if it is not); the
/// type checker decides (cpp_typecheckt::expand_msc_if_exists_initializers).
/// As in clang++ -fms-extensions, a comma separates the elements from the
/// next ones unless the elements end with one.
/// \param [in,out] list: the braced initializer list
/// \param [out] ends_with_comma: whether the group ends the list with a
///   comma
/// \return false on a syntax error
bool Parser::rMSC_if_existsInitializer(exprt &list, bool &ends_with_comma)
{
  cpp_tokent keyword, tk;
  lex.get_token(keyword);
  if(keyword.kind != TOK_MSC_IF_EXISTS && keyword.kind != TOK_MSC_IF_NOT_EXISTS)
    return false;

  exprt name;
  if(lex.get_token(tk) != '(' || !rVarName(name))
    return false;
  exprt elements;
  if(
    lex.get_token(tk) != ')' || lex.LookAhead(0) != '{' ||
    !rInitializeExpr(elements))
  {
    return false;
  }
  const bool elements_end_with_comma = braced_initializer_list_ends_with_comma;

  exprt group{
    keyword.kind == TOK_MSC_IF_EXISTS ? ID_msc_if_exists
                                      : ID_msc_if_not_exists};
  group.add_to_operands(std::move(name), std::move(elements));
  set_location(group, keyword);
  list.add_to_operands(std::move(group));
  parse_tree.has_msc_if_exists_initializer = true;

  if(elements_end_with_comma)
  {
    ends_with_comma = true;
    return true;
  }
  else if(lex.LookAhead(0) == ',')
  {
    lex.get_token(tk);
    ends_with_comma = lex.LookAhead(0) == '}';
    return true;
  }
  else
    return lex.LookAhead(0) == '}';
}

/*
  expression.list                                     [expr.post]
  : initializer.list

  C++11 [expr.post] (A.4): expression-list is an initializer-list,
  which includes braced-init-lists.
  This assumes that the next token following the list is ')'.
*/
bool Parser::rFunctionArguments(exprt &args)
{
  exprt exp;
  cpp_tokent tk;

  args=exprt(irep_idt());
  if(lex.LookAhead(0)==')')
    return true;

  for(;;)
  {
    if(!rInitializeExpr(exp))
      return false;

    args.add_to_operands(std::move(exp));

    if(lex.LookAhead(0)==TOK_ELLIPSIS &&
       (lex.LookAhead(1)==')' || lex.LookAhead(1)==','))
    {
      lex.get_token(tk);
      // N5008 [temp.variadic]/6.5: a pack expansion in a function-call
      // argument list (`pattern...`).  Mark the just-parsed argument as a
      // pack expansion so that template substitution expands it into one
      // argument per pack element.  (Previously the ellipsis was silently
      // discarded, which is harmless for a value parameter pack -- recovered
      // by name during body expansion -- but loses a type-pack expression
      // such as `declval<A>()...` used in a `decltype`.)
      if(!args.operands().empty())
        args.operands().back().set(ID_ellipsis, true);

      if(lex.LookAhead(0)==')')
        return true;
      lex.get_token();
    }
    else if(lex.LookAhead(0)!=',')
      return true;
    else
      lex.get_token(tk);
  }
}

/*
  enum.specifier                                      [dcl.enum]
  : enum.head '{' enumerator.list? '}'
  | enum.head '{' enumerator.list ',' '}'

  enum.head
  : enum.key attribute.specifier.seq? identifier? enum.base?
  | enum.key attribute.specifier.seq? nested.name.specifier identifier
    enum.base?

  enum.key : ENUM | ENUM CLASS | ENUM STRUCT

  enum.base : ':' type.specifier.seq

  opaque.enum.declaration
  : enum.key attribute.specifier.seq? identifier enum.base? ';'

  C++11 [dcl.enum] (A.6)
*/
bool Parser::rEnumSpec(typet &spec)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rEnumSpec 1\n";
#endif

  cpp_tokent tk;

  if(lex.get_token(tk)!=TOK_ENUM)
    return false;

  spec=cpp_enum_typet();
  set_location(spec, tk);

  spec.add_subtype().make_nil();

  // C++11 enum classes
  if(lex.LookAhead(0)==TOK_CLASS)
  {
    lex.get_token(tk);
    spec.set(ID_C_class, true);
  }

  // C++11 [dcl.enum] (A.6): attribute-specifier-seq after enum-key
  if(!optAttribute(spec))
    return false;

  // Like the struct/union unwrap in rClassSpec: a GCC attribute
  // (user-reported `enum __attribute__((__packed__)) E { ... }`)
  // turned the enum-specifier into a merged_type via merge_types; the
  // remainder of this function attaches the TAG, underlying type and
  // BODY to `spec`, so with the wrapper in place they landed on the
  // merged node and the enum stayed anonymous and bodyless.  Unwrap,
  // recording the known attributes as flags on the enum type; unwrap
  // only when every subtype is recognised (conservative).
  if(spec.id() == ID_merged_type)
  {
    typet unwrapped;
    bool have_enum = false;
    bool packed = false;
    bool all_known = true;
    for(auto &sub : to_type_with_subtypes(spec).subtypes())
    {
      if(sub.id() == ID_c_enum)
      {
        have_enum = true;
        unwrapped = sub;
      }
      else if(sub.id() == ID_packed)
        packed = true;
      else
        all_known = false;
    }
    // (a default-constructed typet is not nil -- test the flag, not
    // unwrapped.is_not_nil())
    if(have_enum && all_known)
    {
      unwrapped.add_source_location() = spec.source_location();
      if(packed)
        unwrapped.set(ID_C_packed, true);
      spec = unwrapped;
    }
  }

  if(lex.LookAhead(0)!='{' &&
     lex.LookAhead(0)!=':')
  {
    // Visual Studio allows full names for the tag,
    // not just an identifier
    irept name;

    if(!rName(name))
      return false;

    spec.add(ID_tag).swap(name);

    // Register enum tag so the parser can distinguish it from
    // concept names in template parameter lists.
    const irept &tag = spec.find(ID_tag);
    if(!tag.get_sub().empty())
    {
      irep_idt base = tag.get_sub().front().get(ID_identifier);
      if(!base.empty() && lookup_id(base) == nullptr)
        add_id(tag, new_scopet::kindt::TAG);
    }
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rEnumSpec 2\n";
#endif

  // C++11 enums have an optional underlying type
  if(lex.LookAhead(0)==':')
  {
    lex.get_token(tk); // read the colon
    if(!rTypeName(spec.add_subtype()))
      return false;
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rEnumSpec 3\n";
#endif

  if(lex.LookAhead(0)!='{')
    return true; // ok, no body

  lex.get_token(tk);

  if(lex.LookAhead(0)=='}')
  {
    // there is still a body, just an empty one!
    spec.add(ID_body);
  }
  else
    if(!rEnumBody(spec.add(ID_body)))
      return false;

  // there must be closing '}'

  if(lex.get_token(tk)!='}')
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rEnumSpec 4\n";
#endif

  return true;
}

/*
  enumerator.list                                     [dcl.enum]
  : enumerator.definition
  | enumerator.list ',' enumerator.definition

  enumerator.definition
  : enumerator
  | enumerator '=' constant.expression

  enumerator : identifier

  C++11 [dcl.enum] (A.6)
*/
bool Parser::rEnumBody(irept &body)
{
  body.clear();

  for(;;)
  {
    cpp_tokent tk, tk2;

    if(lex.LookAhead(0)=='}')
      return true;

    if(!is_identifier(lex.get_token(tk)))
      return false;

    body.get_sub().push_back(irept());
    irept &n=body.get_sub().back();
    set_location(n, tk);
    n.set(ID_name, tk.data.get(ID_C_base_name));

    // skip any attributes on enumerators
    typet discarded_attribute;
    if(!optAttribute(discarded_attribute))
      return false;

    if(lex.LookAhead(0, tk2)=='=') // set the constant
    {
      lex.get_token(tk2); // read the '='

      exprt exp;

      if(!rExpression(exp, false))
      {
        if(!SyntaxError())
          return false;        // too many errors

        SkipTo('}');
        body.clear();          // empty
        return true;           // error recovery
      }

      n.add(ID_value).swap(exp);
    }
    else
      n.add(ID_value).make_nil();

    if(lex.LookAhead(0)!=',')
      return true;

    lex.get_token(tk);
  }
}

/*
  class.specifier                                     [class]
  : class.head '{' member.specification? '}'

  class.head
  : class.key attribute.specifier.seq? class.head.name class.virt.specifier?
    base.clause?
  | class.key attribute.specifier.seq? base.clause?

  class.key : CLASS | STRUCT | UNION

  C++11 [class] (A.8).  Also handles INTERFACE (MS extension).
*/
/// Fold GCC attributes merged around a class-specifier back onto the
/// struct/union node as flags.  merge_types turns `__attribute__((packed))
/// struct S {...}` and `struct S {...} __attribute__((packed, aligned(16)))`
/// alike into a merged_type whose subtypes are the attribute nodes and the
/// class; the remainder of parsing and, for a class TEMPLATE, the
/// typechecker's `is_class_template()` test expect the class node itself
/// (N5008 [class.pre]/2: an attribute appertains to the entity it
/// follows).  Attributes are folded only when every merged subtype is
/// recognised (conservative); nested merged_types (`packed, aligned(16)`
/// parsed into one attribute group) are flattened first.
void Parser::unwrap_attributed_class_spec(typet &spec)
{
  if(spec.id() != ID_merged_type)
    return;
  std::vector<typet> flat;
  std::function<void(const typet &)> flatten = [&](const typet &t)
  {
    if(t.id() == ID_merged_type)
    {
      for(const auto &sub : to_type_with_subtypes(t).subtypes())
        flatten(sub);
    }
    else
      flat.push_back(t);
  };
  flatten(spec);
  typet unwrapped;
  bool have_class = false;
  bool packed = false;
  bool have_alignment = false;
  irept alignment;
  irept pragma_pack;
  bool have_pragma_pack = false; // (a default-constructed irept is not nil)
  bool all_known = true;
  for(const auto &sub : flat)
  {
    if(sub.id() == ID_struct || sub.id() == ID_union)
    {
      if(have_class)
        all_known = false; // two classes: not the shape we fold
      have_class = true;
      unwrapped = sub;
    }
    else if(sub.id() == ID_packed)
      packed = true;
    else if(sub.id() == ID_aligned && sub.get_bool(ID_C_pragma_pack))
    {
      // the #pragma pack(n) cap of the member (apply_pragma_pack), not an
      // alignment of the type
      pragma_pack = sub.find(ID_size);
      have_pragma_pack = true;
    }
    else if(sub.id() == ID_aligned)
    {
      have_alignment = true;
      alignment = sub.find(ID_size);
    }
    else
      all_known = false;
  }
  if(have_class && all_known)
  {
    unwrapped.add_source_location() = spec.source_location();
    if(packed)
      unwrapped.set(ID_C_packed, true);
    if(have_pragma_pack)
      unwrapped.add(ID_C_pragma_pack) = pragma_pack;
    if(have_alignment)
    {
      // `struct alignas(16) S { ... } __attribute__((aligned(4)))': the
      // class-head alignas is already on the class node; g++ takes the
      // strictest of the specifiers ([dcl.align]/4)
      const exprt &existing =
        static_cast<const exprt &>(unwrapped.find(ID_C_alignment));
      const auto existing_value = existing.is_nil()
                                    ? std::optional<mp_integer>{}
                                    : numeric_cast<mp_integer>(existing);
      const auto given_value =
        numeric_cast<mp_integer>(static_cast<const exprt &>(alignment));
      if(!(existing_value.has_value() && given_value.has_value() &&
           *existing_value > *given_value))
      {
        unwrapped.set(ID_C_alignment, alignment);
      }
    }
    spec = unwrapped;
  }
}

bool Parser::rClassSpec(typet &spec)
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rClassSpec 1\n";
#endif

  int t=lex.get_token(tk);
  if(t!=TOK_CLASS && t!=TOK_STRUCT &&
     t!=TOK_UNION && t!=TOK_INTERFACE)
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rClassSpec 2\n";
#endif

  if(t==TOK_CLASS)
  {
    spec=typet(ID_struct);
    spec.set(ID_C_class, true);
  }
  else if(t==TOK_INTERFACE) // MS-specific
  {
    spec=typet(ID_struct);
    spec.set(ID_C_interface, true);
  }
  else if(t==TOK_STRUCT)
    spec=typet(ID_struct);
  else if(t==TOK_UNION)
    spec=typet(ID_union);
  else
    UNREACHABLE;

  set_location(spec, tk);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rClassSpec 3\n";
#endif

  if(!optAlignas(spec))
    return false;

  // If alignas turned the struct/union into a merged_type, unwrap it:
  // store the alignment directly on the struct/union type.
  if(spec.id() == ID_merged_type)
  {
    typet unwrapped;
    bool have_class = false;
    bool have_alignment = false;
    irept alignment;
    for(auto &sub : to_type_with_subtypes(spec).subtypes())
    {
      if(sub.id() == ID_struct || sub.id() == ID_union)
      {
        have_class = true;
        unwrapped = sub;
      }
      else if(sub.id() == ID_aligned)
      {
        have_alignment = true;
        alignment = sub.find(ID_size);
      }
    }
    if(have_class)
    {
      unwrapped.add_source_location() = spec.source_location();
      if(have_alignment)
        unwrapped.set(ID_C_alignment, alignment);
      spec = unwrapped;
    }
  }

  if(!optAttribute(spec))
    return false;

  // Like the alignas unwrap above: a GCC attribute (e.g. libc++
  // <string>'s `struct __attribute__((__packed__)) { ... }` rep)
  // turned the struct/union into a merged_type via merge_types.  The
  // remainder of this function attaches the TAG, bases and BODY to
  // `spec` -- with the wrapper in place they land on the merged node,
  // the struct subtype stays bodyless, and the typechecker sees an
  // incomplete anonymous member whose members never resolve.  Unwrap,
  // recording the known attributes as flags on the struct/union type;
  // unwrap only when every subtype is recognised (conservative).
  unwrap_attributed_class_spec(spec);

  if(lex.LookAhead(0) == '{' || lex.LookAhead(0) == ':')
  {
    // no tag
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rClassSpec 4\n";
#endif

    if(lex.LookAhead(0) == ':')
    {
      if(!rBaseSpecifiers(spec.add(ID_bases)))
        return false;
    }
  }
  else
  {
    irept name;

    if(!rName(name))
      return false;

    spec.add(ID_tag).swap(name);

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rClassSpec 5\n";
#endif

    t=lex.LookAhead(0);

    // class-virt-specifier: final
    if(is_identifier(t))
    {
      cpp_tokent peek;
      lex.LookAhead(0, peek);
      if(peek.text == "final")
      {
        lex.get_token(peek);
        spec.set(ID_final, true);
        t = lex.LookAhead(0);
      }
    }

    if(t==':')
    {
      if(!rBaseSpecifiers(spec.add(ID_bases)))
        return false;
    }
    else if(t=='{')
    {
    }
    else
    {
      // Forward declaration - register the tag in the scope
      new_scopet::kindt kind = in_template_scope()
                                 ? new_scopet::kindt::CLASS_TEMPLATE
                                 : new_scopet::kindt::TAG;
      add_id(spec.find(ID_tag), kind);
      return true;
    }
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rClassSpec 6\n";
#endif

  save_scopet saved_scope(current_scope);
  {
    new_scopet::kindt kind = in_template_scope()
                               ? new_scopet::kindt::CLASS_TEMPLATE
                               : new_scopet::kindt::TAG;
    make_sub_scope(spec.find(ID_tag), kind);
  }

  exprt body;

  if(!rClassBody(body))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rClassSpec 7\n";
#endif

  ((exprt&)spec.add(ID_body)).operands().swap(body.operands());

  // `#pragma pack(n)' in effect at the closing brace: the class's own
  // alignment is capped at n (its base subobjects too -- see
  // cpp_typecheck_bases.cpp).  The members carry the cap individually, so
  // pack(1) already lays the class out like `packed'; it is NOT marked
  // packed (unlike the C grammar's pragma_packed rule): GCC's non-POD rule
  // for packed structs distinguishes a `packed' class type from one merely
  // defined under `#pragma pack(1)' (only the attribute sets TYPE_PACKED).
  {
    cpp_tokent next;
    lex.LookAhead(0, next);
    if(next.pragma_pack > 0)
    {
      spec.add(ID_C_pragma_pack) =
        from_integer(next.pragma_pack, signed_int_type());
    }
  }
  return true;
}

/*
  base.clause                                         [class.derived]
  : ':' base.specifier.list

  base.specifier.list
  : base.specifier '...'?
  | base.specifier.list ',' base.specifier '...'?

  base.specifier
  : attribute.specifier.seq? base.type.specifier
  | attribute.specifier.seq? VIRTUAL access.specifier? base.type.specifier
  | attribute.specifier.seq? access.specifier VIRTUAL? base.type.specifier

  C++11 [class.derived] (A.9)
*/
bool Parser::rBaseSpecifiers(irept &bases)
{
  cpp_tokent tk;

  if(lex.get_token(tk)!=':')
    return false;

  for(;;)
  {
    int t=lex.LookAhead(0);
    irept base(ID_base);

    if(t==TOK_VIRTUAL)
    {
      lex.get_token(tk);
      base.set(ID_virtual, true);
      t=lex.LookAhead(0);
    }

    if(t==TOK_PUBLIC || t==TOK_PROTECTED || t==TOK_PRIVATE)
    {
      switch(lex.get_token(tk))
      {
       case TOK_PUBLIC:
        base.set(ID_protection, ID_public);
        break;

       case TOK_PROTECTED:
        base.set(ID_protection, ID_protected);
        break;

       case TOK_PRIVATE:
        base.set(ID_protection, ID_private);
        break;

       default:
        UNREACHABLE;
      }

      t=lex.LookAhead(0);
    }

    if(t==TOK_VIRTUAL)
    {
      lex.get_token(tk);
      base.set(ID_virtual, true);
    }

    if(!rName(base.add(ID_name)))
      return false;

    if(lex.LookAhead(0)==TOK_ELLIPSIS)
    {
      lex.get_token();

      // N5008 [class.derived.general] grammar: a base-specifier may be a
      // pack expansion; record it for instantiation-time expansion
      // ([temp.variadic]/6.6).
      base.set(ID_ellipsis, true);
    }

    bases.get_sub().push_back(irept());
    bases.get_sub().back().swap(base);

    if(lex.LookAhead(0)!=',')
      return true;
    else
      lex.get_token(tk);
  }
}

/*
  member.specification                                [class.mem]
  : member.declaration member.specification?
  | access.specifier ':' member.specification?

  member.declaration
  : attribute.specifier.seq? decl.specifier.seq? member.declarator.list? ';'
  | function.definition ';'?
  | using.declaration
  | static_assert.declaration
  | template.declaration
  | alias.declaration

  C++11 [class.mem] (A.8)
*/
bool Parser::rClassBody(exprt &body)
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rClassBody 0\n";
#endif

  if(lex.get_token(tk)!='{')
    return false;

  exprt members=exprt("cpp-class-body");

  set_location(members, tk);

  while(lex.LookAhead(0)!='}')
  {
    cpp_itemt member;

    if(!rClassMember(member))
    {
      if(!SyntaxError())
        return false;        // too many errors

      SkipTo('}');
      lex.get_token(tk);
      // body=Ptree::List(ob, nil, new Leaf(tk));
      return true;        // error recovery
    }
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rClassBody "
              << member.pretty() << '\n';
#endif

    members.add_to_operands(
      std::move(static_cast<exprt &>(static_cast<irept &>(member))));
  }

  lex.get_token(tk);
  body.swap(members);
  return true;
}

/*
  class.member (see member.declaration above)         [class.mem]
  : access.specifier ':'
  | ';'
  | typedef.declaration
  | template.declaration
  | using.declaration
  | alias.declaration
  | static_assert.declaration
  | declaration
  | access.decl

  C++11 [class.mem] (A.8)
*/
bool Parser::rClassMember(cpp_itemt &member)
{
  cpp_tokent tk1, tk2;

  int t=lex.LookAhead(0);

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rClassMember 0 " << t
            << '\n';
#endif // DEBUG

  if(t==TOK_PUBLIC || t==TOK_PROTECTED || t==TOK_PRIVATE)
  {
    switch(lex.get_token(tk1))
    {
    case TOK_PUBLIC:
      member.id("cpp-public");
      break;

    case TOK_PROTECTED:
      member.id("cpp-protected");
      break;

    case TOK_PRIVATE:
      member.id("cpp-private");
      break;

    default:
      UNREACHABLE;
    }

    set_location(member, tk1);

    if(lex.get_token(tk2)!=':')
      return false;

    return true;
  }
  else if(t==';')
    return rNullDeclaration(member.make_declaration());
  else if(t==TOK_TYPEDEF)
    return rTypedef(member.make_declaration());
  else if(t==TOK_TEMPLATE)
    return rTemplateDecl(member.make_declaration());
  else if(t==TOK_USING)
    return rUsingOrTypedef(member);
  else if(t==TOK_STATIC_ASSERT)
    return rStaticAssert(member.make_static_assert());
  else
  {
    // Handle __attribute__(...) typedef in class body
    if(t == TOK_GCC_ATTRIBUTE)
    {
      cpp_token_buffert::post attr_pos = lex.Save();
      typet discard;
      if(optAttribute(discard) && lex.LookAhead(0) == TOK_TYPEDEF)
        return rTypedef(member.make_declaration());
      lex.Restore(attr_pos);
    }

    cpp_token_buffert::post pos=lex.Save();

    // N5008 [class.friend]/3 (C++26): friend-type-declaration:
    //   friend friend-type-specifier-list ;
    // whose elements may be pack expansions (`friend Ts...;').  The single
    // non-expanded form is left to rDeclaration.
    if(t == TOK_FRIEND)
    {
      cpp_tokent friend_tk;
      lex.get_token(friend_tk);
      irept types{ID_type};
      bool any_pack = false;
      bool ok = true;
      for(;;)
      {
        if(lex.LookAhead(0) == TOK_TYPENAME)
        {
          cpp_tokent typename_tk;
          lex.get_token(typename_tk);
        }
        irept name;
        if(!rName(name))
        {
          ok = false;
          break;
        }
        typet type{static_cast<const typet &>(name)};
        if(lex.LookAhead(0) == TOK_ELLIPSIS)
        {
          cpp_tokent ellipsis_tk;
          lex.get_token(ellipsis_tk);
          type.set(ID_ellipsis, true);
          any_pack = true;
        }
        types.get_sub().push_back(std::move(type));
        if(lex.LookAhead(0) != ',')
          break;
        cpp_tokent comma_tk;
        lex.get_token(comma_tk);
      }
      if(
        ok && lex.LookAhead(0) == ';' &&
        (any_pack || types.get_sub().size() > 1))
      {
        cpp_tokent semicolon_tk;
        lex.get_token(semicolon_tk);
        cpp_declarationt &declaration = member.make_declaration();
        declaration.member_spec().set_friend(true);
        declaration.type() =
          static_cast<const typet &>(types.get_sub().front());
        declaration.add("#friend_types") = std::move(types);
        set_location(declaration, friend_tk);
        return true;
      }
      lex.Restore(pos);
    }

    cpp_tokent first_token;
    lex.LookAhead(0, first_token);
    if(rDeclaration(member.make_declaration()))
    {
      apply_pragma_pack(member.get_declaration(), first_token.pragma_pack);
      return true;
    }

    lex.Restore(pos);
    return rAccessDecl(member.make_declaration());
  }
}

/// `\#pragma pack(n)` (a GCC/MSVC extension, not N5008) caps the alignment
/// of every data member declared while it is in effect.  As the C grammar
/// does (parser.y member_declaring_list), communicate the cap to the
/// member's type as a pragma-marked `aligned` node; ansi_c_convert_typet
/// turns it into ID_C_pragma_pack and padding.cpp applies it.  Only
/// non-static data members are laid out: skip member functions, static
/// members and nested type definitions.
void Parser::apply_pragma_pack(cpp_declarationt &declaration, int pack)
{
  if(pack <= 0)
    return;
  if(declaration.declarators().empty())
  {
    // an anonymous struct/union member (`struct { ... };', a GCC
    // extension) is a data member too; a nested class DEFINITION is not
    const typet &t = declaration.type();
    const bool anonymous_member = (t.id() == ID_struct || t.id() == ID_union) &&
                                  t.find(ID_body).is_not_nil() &&
                                  t.find(ID_tag).is_nil();
    if(!anonymous_member)
      return;
  }
  if(declaration.storage_spec().is_static())
    return;
  for(const auto &d : declaration.declarators())
  {
    if(d.type().id() == ID_function_type)
      return;
  }
  typet attr(ID_aligned);
  attr.set(ID_C_pragma_pack, true);
  attr.add(ID_size, from_integer(pack, signed_int_type()));
  merge_types(attr, declaration.type());
}

/*
  access.declaration                                  C++03 [class.access.dcl]
  : qualified.id ';'

  e.g. Base::member;

  C++03 [class.access.dcl] (deprecated there and removed in C++11; a
  using-declaration replaces it)
*/
bool Parser::rAccessDecl(cpp_declarationt &mem)
{
  cpp_namet name;
  cpp_tokent tk;

  if(!rName(name))
    return false;

  if(lex.get_token(tk)!=';')
    return false;

  cpp_declaratort name_decl;
  name_decl.name() = name;
  mem.declarators().push_back(name_decl);

  // mem=new PtreeAccessDecl(new PtreeName(name, encode),
  //                           Ptree::List(new Leaf(tk)));
  return true;
}

/*
  expression                                          [gram.expr]
  : assignment.expression
  | expression ',' assignment.expression              (left-to-right)

  C++11 [expr.comma] (A.4)
*/
bool Parser::rCommaExpression(exprt &exp)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rCommaExpression 0\n";
#endif

  if(!rExpression(exp, false))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rCommaExpression 1\n";
#endif

  while(lex.LookAhead(0)==',')
  {
    cpp_tokent tk;

    lex.get_token(tk);

    // C++17 right fold expression: (expr , ...)
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      cpp_tokent ellipsis_tk;
      lex.get_token(ellipsis_tk);
      exprt fold("cpp_right_fold");
      fold.set("fold_op", ID_comma);
      fold.add_to_operands(std::move(exp));
      set_location(fold, tk);
      // N5008 [expr.prim.fold]/1: binary fold `(init , ... , pack)'
      // (libstdc++'s <bits/funcwrap.h>: `(nullptr, ..., __args)')
      if(lex.LookAhead(0) == ',')
      {
        lex.get_token(tk);
        exprt pack;
        if(!rExpression(pack, false))
          return false;
        fold.id("cpp_binary_fold");
        fold.add_to_operands(std::move(pack));
      }
      exp.swap(fold);
      return true;
    }

    exprt right;
    if(!rExpression(right, false))
      return false;

    exprt left;
    left.swap(exp);

    exp=exprt(ID_comma);
    exp.add_to_operands(std::move(left), std::move(right));
    set_location(exp, tk);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rCommaExpression 2\n";
#endif

  return true;
}

/*
  assignment.expression                               [expr.assign]
  : conditional.expression
  | logical.or.expression assignment.operator initializer.clause
  | throw.expression

  assignment.operator: one of
    = *= /= %= += -= >>= <<= &= ^= |=

  C++11 [expr.ass] (A.4): the RHS of an assignment is an
  initializer-clause, which includes braced-init-lists.
  throw-expression is an assignment-expression.
*/
bool Parser::rExpression(exprt &exp, bool template_args)
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rExpression 0\n";
#endif

  if(lex.LookAhead(0) == TOK_THROW)
    return rThrowExpr(exp);

  if(!rConditionalExpr(exp, template_args))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rExpression 1\n";
#endif

  int t=lex.LookAhead(0);

  if(t=='=' ||
     t==TOK_MULTASSIGN || t==TOK_DIVASSIGN || t==TOK_MODASSIGN ||
     t==TOK_PLUSASSIGN || t==TOK_MINUSASSIGN || t==TOK_SHLASSIGN ||
     t==TOK_SHRASSIGN  || t==TOK_ANDASSIGN ||
     t==TOK_XORASSIGN  || t==TOK_ORASSIGN)
  {
    lex.get_token(tk);

    irep_idt statement;
    if(t == '=')
      statement = ID_assign;
    else if(t == TOK_PLUSASSIGN)
      statement = ID_assign_plus;
    else if(t == TOK_MINUSASSIGN)
      statement = ID_assign_minus;
    else if(t == TOK_MULTASSIGN)
      statement = ID_assign_mult;
    else if(t == TOK_DIVASSIGN)
      statement = ID_assign_div;
    else if(t == TOK_MODASSIGN)
      statement = ID_assign_mod;
    else if(t == TOK_SHLASSIGN)
      statement = ID_assign_shl;
    else if(t == TOK_SHRASSIGN)
      statement = ID_assign_shr;
    else if(t == TOK_ANDASSIGN)
      statement = ID_assign_bitand;
    else if(t == TOK_XORASSIGN)
      statement = ID_assign_bitxor;
    else
      statement = ID_assign_bitor;

    // N5008 [expr.prim.fold]/1: the assignment operators are fold-operators
    // -- `(e = ...)', `(e = ... = pack)' (libstdc++ 16 <format>'s
    // `(__u._M_bool = ... = __value)').  The fold's operator is the
    // assignment's statement; typecheck_expr turns each expanded
    // `statement(lhs, rhs)' node into the assignment.
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      cpp_tokent ellipsis_tk;
      lex.get_token(ellipsis_tk);
      exprt fold("cpp_right_fold");
      fold.set("fold_op", statement);
      fold.add_to_operands(std::move(exp));
      set_location(fold, tk);
      if(lex.LookAhead(0) == t)
      {
        cpp_tokent op_tk;
        lex.get_token(op_tk);
        exprt init;
        if(!rCastExpr(init))
          return false;
        fold.id("cpp_binary_fold");
        fold.add_to_operands(std::move(init));
      }
      exp.swap(fold);
      return true;
    }

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rExpression 2\n";
#endif

    exprt right;
    if(!rInitializeExpr(right))
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rExpression 3\n";
#endif

    exprt left;
    left.swap(exp);

    exp=exprt(ID_side_effect);

    if(t=='=')
      exp.set(ID_statement, ID_assign);
    else if(t==TOK_PLUSASSIGN)
      exp.set(ID_statement, ID_assign_plus);
    else if(t==TOK_MINUSASSIGN)
      exp.set(ID_statement, ID_assign_minus);
    else if(t==TOK_MULTASSIGN)
      exp.set(ID_statement, ID_assign_mult);
    else if(t==TOK_DIVASSIGN)
      exp.set(ID_statement, ID_assign_div);
    else if(t==TOK_MODASSIGN)
      exp.set(ID_statement, ID_assign_mod);
    else if(t==TOK_SHLASSIGN)
      exp.set(ID_statement, ID_assign_shl);
    else if(t==TOK_SHRASSIGN)
      exp.set(ID_statement, ID_assign_shr);
    else if(t==TOK_ANDASSIGN)
      exp.set(ID_statement, ID_assign_bitand);
    else if(t==TOK_XORASSIGN)
      exp.set(ID_statement, ID_assign_bitxor);
    else if(t==TOK_ORASSIGN)
      exp.set(ID_statement, ID_assign_bitor);

    exp.add_to_operands(std::move(left), std::move(right));
    set_location(exp, tk);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rExpression 4\n";
#endif

  return true;
}

/*
  conditional.expression                              [expr.cond]
  : logical.or.expression
  | logical.or.expression '?' expression ':' assignment.expression

  C++11 [expr.cond] (A.4): right-to-left associativity.
*/
bool Parser::rConditionalExpr(exprt &exp, bool template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rConditionalExpr 0\n";
#endif

  if(!rLogicalOrExpr(exp, template_args))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rConditionalExpr 1\n";
#endif

  if(lex.LookAhead(0)=='?')
  {
    cpp_tokent tk1, tk2;
    exprt then, otherwise;

    lex.get_token(tk1);

    // GNU extension `a ?: b': the value of a if it is nonzero (a is evaluated
    // once), else that of b; represented as by the C front-end
    if(lex.LookAhead(0) == ':')
    {
      lex.get_token(tk2);
      if(!rExpression(otherwise, template_args))
        return false;

      side_effect_exprt gcc_conditional{
        ID_gcc_conditional_expression, typet{}, source_locationt{}};
      gcc_conditional.add_to_operands(std::move(exp), std::move(otherwise));
      exp.swap(gcc_conditional);
      set_location(exp, tk1);
      return true;
    }

    if(!rCommaExpression(then))
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rConditionalExpr 2\n";
#endif

    if(lex.get_token(tk2)!=':')
      return false;

    if(!rExpression(otherwise, template_args))
      return false;

    exprt cond;
    cond.swap(exp);

    exp =
      if_exprt(std::move(cond), std::move(then), std::move(otherwise), typet());
    set_location(exp, tk1);
  }

  return true;
}

/*
  logical.or.expression                               [expr.log.or]
  : logical.and.expression
  | logical.or.expression '||' logical.and.expression (left-to-right)

  C++11 [expr.log.or] (A.4)
*/
bool Parser::rLogicalOrExpr(exprt &exp, bool template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rLogicalOrExpr 0\n";
#endif

  if(!rLogicalAndExpr(exp, template_args))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rLogicalOrExpr 1\n";
#endif

  while(lex.LookAhead(0)==TOK_OROR)
  {
    cpp_tokent tk;
    lex.get_token(tk);

    // C++17 fold expression: (expr || ...)
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk);
      exprt fold("cpp_right_fold");
      fold.set("fold_op", ID_or);
      fold.add_to_operands(std::move(exp));
      set_location(fold, tk);
      // N5008 [expr.prim.fold]/1: binary fold `(init || ... || pack)'
      if(lex.LookAhead(0) == TOK_OROR)
      {
        lex.get_token(tk);
        exprt pack;
        if(!rLogicalAndExpr(pack, template_args))
          return false;
        fold.id("cpp_binary_fold");
        fold.add_to_operands(std::move(pack));
      }
      exp.swap(fold);
      break;
    }

    exprt right;
    if(!rLogicalAndExpr(right, template_args))
      return false;

    exprt left;
    left.swap(exp);

    exp=exprt(ID_or);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

  return true;
}

/*
  logical.and.expression                              [expr.log.and]
  : inclusive.or.expression
  | logical.and.expression '&&' inclusive.or.expression

  C++11 [expr.log.and] (A.4)
*/
bool Parser::rLogicalAndExpr(exprt &exp, bool template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rLogicalAndExpr 1\n";
#endif

  if(!rInclusiveOrExpr(exp, template_args))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rLogicalAndExpr 1\n";
#endif

  while(lex.LookAhead(0)==TOK_ANDAND)
  {
    cpp_tokent tk;
    lex.get_token(tk);

    // C++17 fold expression: (expr && ...)
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk);
      exprt fold("cpp_right_fold");
      fold.set("fold_op", ID_and);
      fold.add_to_operands(std::move(exp));
      set_location(fold, tk);
      // N5008 [expr.prim.fold]/1: binary fold `(init && ... && pack)'
      if(lex.LookAhead(0) == TOK_ANDAND)
      {
        lex.get_token(tk);
        exprt pack;
        if(!rInclusiveOrExpr(pack, template_args))
          return false;
        fold.id("cpp_binary_fold");
        fold.add_to_operands(std::move(pack));
      }
      exp.swap(fold);
      break;
    }

    exprt right;
    if(!rInclusiveOrExpr(right, template_args))
      return false;

    exprt left;
    left.swap(exp);

    exp=exprt(ID_and);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

  return true;
}

/*
  inclusive.or.expression                             [expr.or]
  : exclusive.or.expression
  | inclusive.or.expression '|' exclusive.or.expression

  C++11 [expr.or] (A.4)
*/
bool Parser::rInclusiveOrExpr(exprt &exp, bool template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rInclusiveOrExpr 0\n";
#endif

  if(!rExclusiveOrExpr(exp, template_args))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rInclusiveOrExpr 1\n";
#endif

  while(lex.LookAhead(0)=='|')
  {
    cpp_tokent tk;
    lex.get_token(tk);

    // C++17 fold expression: (expr | ...)
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk);
      exprt fold("cpp_right_fold");
      fold.set("fold_op", ID_bitor);
      fold.add_to_operands(std::move(exp));
      set_location(fold, tk);
      // Check for binary fold: ... | pack
      if(lex.LookAhead(0) == '|')
      {
        lex.get_token(tk);
        exprt pack;
        if(!rExclusiveOrExpr(pack, template_args))
          return false;
        fold.id("cpp_binary_fold");
        fold.add_to_operands(std::move(pack));
      }
      exp.swap(fold);
      break;
    }

    exprt right;
    if(!rExclusiveOrExpr(right, template_args))
      return false;

    exprt left;
    left.swap(exp);

    exp=exprt(ID_bitor);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

  return true;
}

/*
  exclusive.or.expression                             [expr.xor]
  : and.expression
  | exclusive.or.expression '^' and.expression

  C++11 [expr.xor] (A.4)
*/
bool Parser::rExclusiveOrExpr(exprt &exp, bool template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rExclusiveOrExpr 0\n";
#endif

  if(!rAndExpr(exp, template_args))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rExclusiveOrExpr 1\n";
#endif

  while(lex.LookAhead(0)=='^')
  {
    cpp_tokent tk;
    lex.get_token(tk);

    // C++17 fold expression: (expr ^ ...)
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk);
      exprt fold("cpp_right_fold");
      fold.set("fold_op", ID_bitxor);
      fold.add_to_operands(std::move(exp));
      set_location(fold, tk);
      if(lex.LookAhead(0) == '^')
      {
        lex.get_token(tk);
        exprt pack;
        if(!rAndExpr(pack, template_args))
          return false;
        fold.id("cpp_binary_fold");
        fold.add_to_operands(std::move(pack));
      }
      exp.swap(fold);
      break;
    }

    exprt right;
    if(!rAndExpr(right, template_args))
      return false;

    exprt left;
    left.swap(exp);

    exp=exprt(ID_bitxor);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

  return true;
}

/*
  and.expression                                      [expr.bit.and]
  : equality.expression
  | and.expression '&' equality.expression

  C++11 [expr.bit.and] (A.4)
*/
bool Parser::rAndExpr(exprt &exp, bool template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rAndExpr 0\n";
#endif

  if(!rEqualityExpr(exp, template_args))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rAndExpr 1\n";
#endif

  while(lex.LookAhead(0)=='&')
  {
    cpp_tokent tk;
    lex.get_token(tk);

    // C++17 fold expression: (expr & ...)
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk);
      exprt fold("cpp_right_fold");
      fold.set("fold_op", ID_bitand);
      fold.add_to_operands(std::move(exp));
      set_location(fold, tk);
      if(lex.LookAhead(0) == '&')
      {
        lex.get_token(tk);
        exprt pack;
        if(!rEqualityExpr(pack, template_args))
          return false;
        fold.id("cpp_binary_fold");
        fold.add_to_operands(std::move(pack));
      }
      exp.swap(fold);
      break;
    }

    exprt right;
    if(!rEqualityExpr(right, template_args))
      return false;

    exprt left;
    left.swap(exp);

    exp=exprt(ID_bitand);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

  return true;
}

/*
  equality.expression                                 [expr.eq]
  : relational.expression
  | equality.expression '==' relational.expression
  | equality.expression '!=' relational.expression

  C++11 [expr.eq] (A.4)
*/
bool Parser::rEqualityExpr(exprt &exp, bool template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rEqualityExpr 0\n";
#endif

  if(!rRelationalExpr(exp, template_args))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rEqualityExpr 1\n";
#endif

  while(lex.LookAhead(0)==TOK_EQ ||
        lex.LookAhead(0)==TOK_NE)
  {
    cpp_tokent tk;
    lex.get_token(tk);

    exprt right;
    if(!rRelationalExpr(right, template_args))
      return false;

    exprt left;
    left.swap(exp);

    exp=exprt(tk.kind==TOK_EQ?ID_equal:ID_notequal);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

  return true;
}

/*
  relational.expression                               [expr.rel]
  : shift.expression
  | relational.expression '<' shift.expression
  | relational.expression '>' shift.expression
  | relational.expression '<=' shift.expression
  | relational.expression '>=' shift.expression

  C++11 [expr.rel] (A.4)
*/
bool Parser::rRelationalExpr(exprt &exp, bool template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rRelationalExpr 0\n";
#endif

  if(!rShiftExpr(exp, template_args))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rRelationalExpr 1\n";
#endif

  int t;

  while(t = lex.LookAhead(0),
        (t == TOK_LE || t == TOK_GE || t == '<' ||
         (t == '>' && !template_args) || t == TOK_SPACESHIP))
  {
    // When we see '<' and the left operand is a name (possibly
    // wrapped in address_of or other unary operators), it might be
    // a template-id. Try template-id first; fall back to comparison.
    if(t == '<' && !template_args)
    {
      // Find the innermost name expression
      exprt *name_expr = &exp;
      while((name_expr->id() == ID_address_of ||
             name_expr->id() == ID_dereference ||
             name_expr->id() == ID_member) &&
            name_expr->has_operands())
      {
        name_expr = &to_unary_expr(*name_expr).op();
      }

      if(
        name_expr->id() == ID_cpp_name &&
        may_start_template_argument_list(*name_expr))
      {
        auto saved = lex.Save();
        irept args;
        if(rTemplateArgs(args))
        {
          int next = lex.LookAhead(0);
          bool single_arg = args.get_sub().size() <= 1;
          // Unambiguous follow tokens: these can't appear after a
          // comparison, so multi-arg template-ids are safe.
          bool unambiguous_follow =
            next == ')' || next == '}' || next == ';' || next == TOK_ELLIPSIS;
          // Only tokens that a level above the relational expressions
          // consumes: after `a<b>' an arithmetic operator, `(' or `[' could
          // not be parsed (`a < b && c > -1' failed to parse)
          if(
            (single_arg || unambiguous_follow) &&
            (next == '|' || next == '&' || next == '^' || next == ')' ||
             next == ',' || next == ';' || next == TOK_ELLIPSIS ||
             next == TOK_OROR || next == TOK_ANDAND || next == '}'))
          {
            // the same shape as rName/rVarNameCore build: a template_args
            // component holding the arguments
            irept component{ID_template_args};
            component.add(ID_arguments).swap(args);
            name_expr->get_sub().push_back(std::move(component));
            continue;
          }
        }
        lex.Restore(saved);
      }
    }

    cpp_tokent tk;
    lex.get_token(tk);

    exprt right;
    if(!rShiftExpr(right, template_args))
      return false;

    exprt left;
    left.swap(exp);

    irep_idt id;

    switch(t)
    {
    case TOK_LE: id=ID_le; break;
    case TOK_GE: id=ID_ge; break;
    case '<': id=ID_lt; break;
    case '>': id=ID_gt; break;
    case TOK_SPACESHIP:
      id = ID_spaceship;
      break;
    }

    exp=exprt(id);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

  return true;
}

/*
  shift.expression                                    [expr.shift]
  : additive.expression
  | shift.expression '<<' additive.expression
  | shift.expression '>>' additive.expression

  C++11 [expr.shift] (A.4)
*/
bool Parser::rShiftExpr(exprt &exp, bool template_args)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rShiftExpr 0\n";
#endif

  if(!rAdditiveExpr(exp))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rShiftExpr 1\n";
#endif

  while(lex.LookAhead(0)==TOK_SHIFTLEFT ||
        (lex.LookAhead(0)==TOK_SHIFTRIGHT && !template_args))
  {
    cpp_tokent tk;
    lex.get_token(tk);

    exprt right;
    if(!rAdditiveExpr(right))
      return false;

    exprt left;
    left.swap(exp);

    exp=exprt((tk.kind==TOK_SHIFTRIGHT)?ID_shr:ID_shl);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

  return true;
}

/*
  additive.expression                                 [expr.add]
  : multiplicative.expression
  | additive.expression '+' multiplicative.expression
  | additive.expression '-' multiplicative.expression

  C++11 [expr.add] (A.4)
*/
bool Parser::rAdditiveExpr(exprt &exp)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rAdditiveExpr 0\n";
#endif

  if(!rMultiplyExpr(exp))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rAdditiveExpr 1\n";
#endif

  int t;
  while(t=lex.LookAhead(0), (t=='+' || t=='-'))
  {
    cpp_tokent tk;
    lex.get_token(tk);

    // C++17 fold expression: (expr + ...)
    // or binary fold: (expr + ... + pack)
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk);
      exprt fold("cpp_right_fold");
      fold.set("fold_op", t == '+' ? ID_plus : ID_minus);
      fold.add_to_operands(std::move(exp));
      set_location(fold, tk);
      // Check for binary fold: ... op pack
      if(lex.LookAhead(0) == '+' || lex.LookAhead(0) == '-')
      {
        lex.get_token(tk); // consume second operator
        exprt pack;
        if(!rMultiplyExpr(pack))
          return false;
        fold.id("cpp_binary_fold");
        fold.add_to_operands(std::move(pack));
      }
      exp.swap(fold);
      break;
    }

    exprt right;
    if(!rMultiplyExpr(right))
      return false;

    exprt left;
    left.swap(exp);

    irep_idt id;
    switch(t)
    {
    case '+': id=ID_plus; break;
    case '-': id=ID_minus; break;
    }

    exp=exprt(id);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

  return true;
}

/*
  multiplicative.expression                           [expr.mul]
  : pm.expression
  | multiplicative.expression '*' pm.expression
  | multiplicative.expression '/' pm.expression
  | multiplicative.expression '%' pm.expression

  C++11 [expr.mul] (A.4)
*/
bool Parser::rMultiplyExpr(exprt &exp)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rMultiplyExpr 0\n";
#endif

  if(!rPmExpr(exp))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rMultiplyExpr 1\n";
#endif

  int t;
  while(t=lex.LookAhead(0), (t=='*' || t=='/' || t=='%'))
  {
    cpp_tokent tk;
    lex.get_token(tk);

    // C++17 fold expression: (expr * ...)
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk);
      irep_idt fop = t == '*' ? ID_mult : t == '/' ? ID_div : ID_mod;
      exprt fold("cpp_right_fold");
      fold.set("fold_op", fop);
      fold.add_to_operands(std::move(exp));
      set_location(fold, tk);
      if(lex.LookAhead(0) == t)
      {
        lex.get_token(tk);
        exprt pack;
        if(!rPmExpr(pack))
          return false;
        fold.id("cpp_binary_fold");
        fold.add_to_operands(std::move(pack));
      }
      exp.swap(fold);
      break;
    }

    exprt right;
    if(!rPmExpr(right))
      return false;

    exprt left;
    left.swap(exp);

    irep_idt id;
    switch(t)
    {
    case '*': id=ID_mult; break;
    case '/': id=ID_div; break;
    case '%': id=ID_mod; break;
    }

    exp=exprt(id);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rMultiplyExpr 2\n";
#endif

  return true;
}

/*
  pm.expression                                       [expr.mptr.oper]
  : cast.expression
  | pm.expression '.*' cast.expression
  | pm.expression '->*' cast.expression

  C++11 [expr.mptr.oper] (A.4)
*/
bool Parser::rPmExpr(exprt &exp)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rPmExpr 0\n";
#endif

  if(!rCastExpr(exp))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rPmExpr 1\n";
#endif

  while(lex.LookAhead(0)==TOK_DOTPM ||
        lex.LookAhead(0)==TOK_ARROWPM)
  {
    cpp_tokent tk;
    lex.get_token(tk);

    exprt right;
    if(!rCastExpr(right))
      return false;

    exprt left;
    left.swap(exp);

    exp = exprt(ID_pointer_to_member);
    exp.add_to_operands(std::move(left), std::move(right));
    mark_cast_ambiguity_region(exp);
    set_location(exp, tk);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rPmExpr 2\n";
#endif

  return true;
}

/*
  cast.expression                                     [expr.cast]
  : unary.expression
  | '(' type.id ')' cast.expression

  Extension: '(' type.id ')' braced.init.list (GCC/Clang compound literal)

  C++11 [expr.cast] (A.4)
*/
bool Parser::rCastExpr(exprt &exp)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rCastExpr 0\n";
#endif

  if(lex.LookAhead(0)!='(')
    return rUnaryExpr(exp);
  else
  {
    // There is an ambiguity in the C++ grammar as follows:
    // (TYPENAME) + expr   (typecast of unary plus)  vs.
    // (expr) + expr       (sum of two expressions)
    // Same issue with the operators & and - and *

    cpp_tokent tk1, tk2;
    typet tname;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rCastExpr 1\n";
#endif

    cpp_token_buffert::post pos=lex.Save();
    lex.get_token(tk1);

    // this cast-expression is the start of the operand of an enclosing
    // ambiguous cast (see cpp_cast_ambiguity.h)
    const bool group = cast_group_pending;
    cast_group_pending = false;

    if(rTypeName(tname))
    {
      if(lex.get_token(tk2)==')')
      {
        const cast_type_idt kind = classify_cast_type_id(tname);
        const int next = lex.LookAhead(0);

        if(next == '&' && lex.LookAhead(1) == TOK_INTEGER)
        {
          // we have (x) & 123
          // This is likely a binary bit-wise 'and'
        }
        else if(
          kind == cast_type_idt::NOT_A_TYPE ||
          (kind == cast_type_idt::NAME && next == TOK_ANDAND))
        {
          // an expression: `(N) - 1' with a non-type template parameter N,
          // `(p[1]) - 2', `(x) && y'
        }
        else if(next == '{')
        {
          // GCC/Clang extension: (type) { ... }
          exprt exp2;
          if(!rInitializeExpr(exp2))
            return false;

          exp = exprt("explicit-typecast");
          exp.type().swap(tname);
          exp.add_to_operands(std::move(exp2));
          set_location(exp, tk1);
          if(group)
            exp.set(ID_C_cast_ambiguity_group(), "cast");

          return true;
        }
        else
        {
          // N5008 [expr.cast]/1, [dcl.ambig.res]: `(x) - y' and `(x)(y)'
          // are casts only if x names a type
          const bool ambiguous = (kind == cast_type_idt::NAME ||
                                  kind == cast_type_idt::KNOWN_TYPE_NAME) &&
                                 (next == '+' || next == '-' || next == '*' ||
                                  next == '&' || next == '(');
          cast_group_pending = ambiguous && next == '(';
          exprt op;
          const bool parsed = rCastExpr(op);
          cast_group_pending = false;
          if(parsed)
          {
            exp = exprt("explicit-typecast");
            exp.type().swap(tname);
            exp.add_to_operands(std::move(op));
            set_location(exp, tk1);
            if(ambiguous)
            {
              exp.set(ID_C_ambiguous_cast(), next == '(' ? "call" : "unary");
              exp.set(ID_C_cast_ambiguity(), true);
            }
            else
              mark_cast_ambiguity_region(exp);
            if(group)
              exp.set(ID_C_cast_ambiguity_group(), "cast");

            return true;
          }
        }
      }
    }

    lex.Restore(pos);
    cast_group_pending = group;
    const bool parsed = rUnaryExpr(exp);
    cast_group_pending = false;
    return parsed;
  }
}

/// \return how rCastExpr treats the type-id \p tname of `( type-id )`:
///   NOT_A_TYPE for a name the parser knows not to name a type (a non-type
///   template parameter, a function or variable template) and for an array
///   or function declarator applied to a name not known to be a type
///   (`(p[1]) - 2` is a subscript, not a cast to an array type);
///   KNOWN_TYPE_NAME or NAME for any other name that may be an expression;
///   TYPE otherwise
/// N5008 [temp.names]/3: after a name, `<` starts a template-argument-list
/// only if the name is a template-name, which the parser cannot look up.
/// \return false for a name the parser knows not to be a template (a
///   non-type template parameter), and for an unqualified name it has not
///   seen declared when the tokens after the `<` contain `||` or `&&`
///   outside of parentheses before the first `>`: `a < b || a > (c)` with
///   variables a and b are two comparisons, not the template-id `a<b || a>`
///   applied to (c)
bool Parser::may_start_template_argument_list(const irept &name)
{
  const auto &sub = name.get_sub();
  if(sub.size() != 1 || sub[0].id() != ID_name)
    return true;
  const new_scopet *found = lookup_id(sub[0].get(ID_identifier));
  if(found != nullptr)
  {
    return found->is_type() || found->is_template() ||
           found->kind == new_scopet::kindt::TEMPLATE_TEMPLATE_PARAMETER;
  }
  return !logical_operator_before_closing_angle();
}

/// \return whether the tokens after the `<` at the current position contain
///   `||` or `&&` outside of parentheses, brackets, braces and nested
///   template-argument lists before a `>`; an `&&` followed by `,`, `>` or
///   `...` is the declarator of an rvalue reference (`f<T &&>`), not an
///   operator
bool Parser::logical_operator_before_closing_angle()
{
  PRECONDITION(lex.LookAhead(0) == '<');
  std::size_t depth = 0;
  std::size_t angles = 0;
  for(unsigned i = 1;; ++i)
  {
    const int t = lex.LookAhead(i);
    if(t == '(' || t == '[' || t == '{')
      ++depth;
    else if(t == ')' || t == ']' || t == '}')
    {
      if(depth == 0)
        return false;
      --depth;
    }
    else if(t == 0 || t == ';')
      return false;
    else if(depth != 0)
      continue;
    else if(t == '<')
      ++angles;
    else if(t == '>')
    {
      if(angles == 0)
        return false;
      --angles;
    }
    else if(t == TOK_SHIFTRIGHT)
    {
      if(angles <= 1)
        return false;
      angles -= 2;
    }
    else if(angles == 0 && t == TOK_OROR)
      return true;
    else if(angles == 0 && t == TOK_ANDAND)
    {
      const int next = lex.LookAhead(i + 1);
      if(
        next != ',' && next != '>' && next != TOK_SHIFTRIGHT &&
        next != TOK_ELLIPSIS && next != ')')
      {
        return true;
      }
    }
  }
}

Parser::cast_type_idt Parser::classify_cast_type_id(const typet &tname)
{
  const typet *t = &tname;
  bool declarator = false;
  while((t->id() == ID_array || t->id() == ID_function_type) &&
        t->get_sub().size() == 1)
  {
    declarator = true;
    t = &to_type_with_subtype(*t).subtype();
  }

  if(t->id() != ID_cpp_name || t->get_bool(ID_typename))
    return cast_type_idt::TYPE;

  // the type-id of a C-style cast is no type-only context: `(T::type) - y'
  // in a template is a difference
  if(names_member_of_type_template_parameter(*t))
    return cast_type_idt::NOT_A_TYPE;

  cast_type_idt kind = cast_type_idt::NAME;
  const auto &sub = t->get_sub();
  if(
    !sub.empty() && sub.front().id() == ID_name &&
    (sub.size() == 1 ||
     (sub.size() == 2 && sub.back().id() == ID_template_args)))
  {
    if(const new_scopet *found = lookup_id(sub.front().get(ID_identifier)))
    {
      if(
        found->kind == new_scopet::kindt::NON_TYPE_TEMPLATE_PARAMETER ||
        found->kind == new_scopet::kindt::FUNCTION_TEMPLATE ||
        found->kind == new_scopet::kindt::VARIABLE_TEMPLATE)
      {
        kind = cast_type_idt::NOT_A_TYPE;
      }
      else if(
        found->is_type() ||
        found->kind == new_scopet::kindt::TEMPLATE_TEMPLATE_PARAMETER)
      {
        kind = cast_type_idt::KNOWN_TYPE_NAME;
      }
    }
  }

  if(declarator)
  {
    return kind == cast_type_idt::KNOWN_TYPE_NAME ? cast_type_idt::TYPE
                                                  : cast_type_idt::NOT_A_TYPE;
  }
  return kind;
}

/*
  type.id                                             [dcl.name]
  : type.specifier.seq abstract.declarator?

  C++11 [dcl.name] (A.7)
*/
bool Parser::rTypeName(typet &tname)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rTypeName 0\n";
#endif

  typet type_name;

  if(!rTypeSpecifier(type_name, true))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rTypeName 1\n";
#endif

  cpp_declaratort declarator;

  if(!rDeclarator(declarator, kCastDeclarator, false, false))
    return false;

  tname.swap(declarator.type());

  // N5008 [dcl.fct]/10, [over.match.funcs.general]/4: a cv-qualifier-seq (and
  // ref-qualifier) after the parameter list of a function declarator is part of
  // the FUNCTION type (it qualifies the implicit object parameter, `int
  // (S::*)(int) const`).  rDeclarator reports it separately as the declarator's
  // method qualifier; a type-id has no declarator to keep it on, so attach it
  // to the innermost function type it belongs to.  It was previously merged
  // into the type as if it were a cv-qualifier of the declared type, which
  // turned `int (S::*)(int) const` into a pointer-to-member of `const int` with
  // the return type lost (the alias-declaration spelling; the typedef spelling
  // keeps its declarator and never saw this).
  if(!declarator.method_qualifier().id().empty())
  {
    irept *t = &tname;
    while(t->id() != ID_function_type && t->id() != ID_code &&
          !t->get_sub().empty())
      t = &t->get_sub().front();
    if(t->id() == ID_function_type || t->id() == ID_code)
      t->add(ID_method_qualifier) = declarator.method_qualifier();
  }

  // Preserve pack expansion ellipsis from the declarator.
  // rDeclarator sets ellipsis on d_outer (which may be nil);
  // make_subtype replaces nil with the type specifier, losing
  // the flag. Only preserve when the declarator type was nil
  // (i.e., just an ellipsis marker with no actual type).
  bool has_ellipsis = tname.id() == ID_nil && tname.get_bool(ID_ellipsis);

  // make type_name subtype of arg
  make_subtype(type_name, tname);

  if(has_ellipsis)
    tname.set(ID_ellipsis, true);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rTypeName 2\n";
#endif

  return true;
}

/*
  type.name
  | type.specifier { '(' type.specifier ( ',' type.specifier )*
      { {,} Ellipsis } ')' } {cv.qualify} {(ptr.operator)*}
*/
bool Parser::rTypeNameOrFunctionType(typet &tname)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ')
            << "Parser::rTypeNameOrFunctionType 0\n";
#endif

  cpp_token_buffert::post pos=lex.Save();

  if(rTypeName(tname) && lex.LookAhead(0)!='(')
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::rTypeNameOrFunctionType 1\n";
#endif

    if(!optPtrOperator(tname))
      return false;

    return true;
  }

  lex.Restore(pos);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ')
            << "Parser::rTypeNameOrFunctionType 2\n";
#endif

  typet return_type;
  if(!rCastOperatorName(return_type))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ')
            << "Parser::rTypeNameOrFunctionType 3\n";
#endif

  if(lex.LookAhead(0)!='(')
  {
    tname.swap(return_type);

    if(!optPtrOperator(tname))
      return false;

    return true;
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ')
            << "Parser::rTypeNameOrFunctionType 4\n";
#endif

  code_typet type({}, return_type);
  cpp_tokent op;
  lex.get_token(op);

  // TODO -- cruel hack for Clang's type_traits:
  // struct __member_pointer_traits_imp<_Rp (_Class::*)(_Param..., ...),
  //                                    true, false>
  if(
    is_identifier(lex.LookAhead(0)) && lex.LookAhead(1) == TOK_SCOPE &&
    lex.LookAhead(2) == '*' && lex.LookAhead(3) == ')' &&
    lex.LookAhead(4) == '(')
  {
    lex.get_token();
    lex.get_token();
    lex.get_token();
    lex.get_token();
    lex.get_token();
  }
  else if(
    is_identifier(lex.LookAhead(0)) && lex.LookAhead(1) == ')' &&
    lex.LookAhead(2) == '(')
  {
    lex.get_token(op);
    type.set(ID_identifier, op.data.get(ID_C_base_name));
    lex.get_token();
    lex.get_token();
  }
  else if(
    lex.LookAhead(0) == '*' && is_identifier(lex.LookAhead(1)) &&
    lex.LookAhead(2) == ')' && lex.LookAhead(3) == '(')
  {
    lex.get_token(op);
    lex.get_token(op);
    type.set(ID_identifier, op.data.get(ID_C_base_name));
    lex.get_token();
    lex.get_token();
  }

  for(;;)
  {
    // function type parameters

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::rTypeNameOrFunctionType 5\n";
#endif

    int t=lex.LookAhead(0);
    if(t==')')
      break;
    else if(t==TOK_ELLIPSIS)
    {
      cpp_tokent tk;
      lex.get_token(tk);
      type.make_ellipsis();
    }
    else
    {
      cpp_declarationt parameter_declaration;
      if(!rArgDeclaration(parameter_declaration))
        return false;

      code_typet::parametert parameter(typet{});
      parameter.swap(parameter_declaration);
      type.parameters().push_back(parameter);

      t=lex.LookAhead(0);
      if(t == TOK_ELLIPSIS)
      {
        cpp_tokent tk;
        lex.get_token(tk);
        to_cpp_declaration(type.parameters().back())
          .declarators()
          .back()
          .set_has_ellipsis();
        t = lex.LookAhead(0);
      }

      if(t == ',')
      {
        cpp_tokent tk;
        lex.get_token(tk);
      }
      else if(t==')')
        break;
    }
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ')
            << "Parser::rTypeNameOrFunctionType 6\n";
#endif

  cpp_tokent cp;
  lex.get_token(cp);

  // not sure where this one belongs
  if(!optCvQualify(type))
    return false;

  // C++11 [dcl.fct]: optional ref-qualifier (& or &&)
  if(lex.LookAhead(0) == '&')
  {
    cpp_tokent rq;
    lex.get_token(rq);
    type.set(ID_C_ref_qualifier, "&");
  }
  else if(lex.LookAhead(0) == TOK_ANDAND)
  {
    cpp_tokent rq;
    lex.get_token(rq);
    type.set(ID_C_ref_qualifier, "&&");
  }

  // C++17: noexcept as part of the function type
  if(lex.LookAhead(0) == TOK_NOEXCEPT)
  {
    cpp_tokent ne;
    lex.get_token(ne);
    if(lex.LookAhead(0) == '(')
    {
      // noexcept(expression) — consume the expression
      lex.get_token(ne);
      int depth = 1;
      while(depth > 0)
      {
        lex.get_token(ne);
        if(ne.kind == '(')
          ++depth;
        else if(ne.kind == ')')
          --depth;
        else if(ne.kind == '\0')
          return false;
      }
    }
    // Store noexcept on the function type
    type.set(ID_noexcept, true);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ')
            << "Parser::rTypeNameOrFunctionType 7\n";
#endif

  // not sure where this one belongs
  if(!optPtrOperator(type))
    return false;

  tname.swap(type);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ')
            << "Parser::rTypeNameOrFunctionType 8\n";
#endif

  return true;
}

/*
  unary.expression                                    [expr.unary]
  : postfix.expression
  | '++' cast.expression
  | '--' cast.expression
  | unary.operator cast.expression
  | SIZEOF unary.expression
  | SIZEOF '(' type.id ')'
  | SIZEOF '...' '(' identifier ')'
  | ALIGNOF '(' type.id ')'
  | noexcept.expression
  | new.expression
  | delete.expression

  unary.operator: one of  * & + - ! ~

  C++11 [expr.unary] (A.4): throw-expression is handled in rExpression
  as it is an assignment-expression.
*/

bool Parser::rUnaryExpr(exprt &exp)
{
  int t=lex.LookAhead(0);

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rUnaryExpr 0\n";
#endif

  // C++20 co_await/co_yield ([expr.await], [expr.yield]): a side effect
  // with the operand; the type checker reports coroutines as unsupported
  if(t == TOK_CO_AWAIT || t == TOK_CO_YIELD)
  {
    cpp_tokent tk;
    lex.get_token(tk);
    exprt operand;
    if(!rCastExpr(operand))
      return false;
    exp = exprt(ID_side_effect);
    exp.set(ID_statement, t == TOK_CO_AWAIT ? "co_await" : "co_yield");
    set_location(exp, tk);
    exp.add_to_operands(std::move(operand));
    return true;
  }

  // GNU extension: `&&label', the address of a label (labels as values),
  // represented as by the C front-end
  if(t == TOK_ANDAND && is_identifier(lex.LookAhead(1)))
  {
    cpp_tokent tk, label;
    lex.get_token(tk);
    lex.get_token(label);
    exprt label_expr{ID_label};
    label_expr.set(ID_identifier, label.data.get(ID_C_base_name));
    set_location(label_expr, label);
    exp = address_of_exprt{label_expr, pointer_type(void_type())};
    set_location(exp, tk);
    return true;
  }

  if(
    t == '*' || t == '&' || t == '+' || t == '-' || t == '!' || t == '~' ||
    t == TOK_INCR || t == TOK_DECR)
  {
    cpp_tokent tk;
    lex.get_token(tk);

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rUnaryExpr 1\n";
#endif

    exprt right;
    if(!rCastExpr(right))
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rUnaryExpr 2\n";
#endif

    switch(t)
    {
    case '*':
      exp=exprt(ID_dereference);
      break;

    case '&':
      exp=exprt(ID_address_of);
      break;

    case '+':
      exp=exprt(ID_unary_plus);
      break;

    case '-':
      exp=exprt(ID_unary_minus);
      break;

    case '!':
      exp=exprt(ID_not);
      break;

    case '~':
      exp=exprt(ID_bitnot);
      break;

    case TOK_INCR:
      exp=exprt(ID_side_effect);
      exp.set(ID_statement, ID_preincrement);
      break;

    case TOK_DECR:
      exp=exprt(ID_side_effect);
      exp.set(ID_statement, ID_predecrement);
      break;

    default:
      UNREACHABLE;
    }

    exp.add_to_operands(std::move(right));
    set_location(exp, tk);
    mark_cast_ambiguity_region(exp);

    return true;
  }
  else if(t==TOK_SIZEOF)
    return rSizeofExpr(exp);
  else if(t==TOK_ALIGNOF)
    return rAlignofExpr(exp);
  else if(t == TOK_DATASIZEOF)
  {
    // Clang's __datasizeof ( type-id ): the Itanium C++ ABI's dsize
    cpp_tokent tk, op, cp;
    lex.get_token(tk);
    if(lex.get_token(op) != '(')
      return false;
    typet tname;
    if(!rTypeName(tname))
      return false;
    if(lex.get_token(cp) != ')')
      return false;
    exp = exprt(ID_cpp_datasizeof);
    exp.add(ID_type_arg).swap(tname);
    set_location(exp, tk);
    return true;
  }
  else if(t == TOK_BUILTIN_VA_ARG)
  {
    // GCC's and Clang's __builtin_va_arg(ap, type-id), what <cstdarg>'s
    // va_arg expands to ([cstdarg.syn], C17 7.16.1.1)
    cpp_tokent tk;
    lex.get_token(tk);
    if(lex.get_token(tk) != '(')
      return false;
    exprt ap;
    if(!rExpression(ap, false))
      return false;
    if(lex.get_token(tk) != ',')
      return false;
    typet tname;
    if(!rTypeName(tname))
      return false;
    if(lex.get_token(tk) != ')')
      return false;
    exp = exprt(ID_gcc_builtin_va_arg);
    exp.add_to_operands(std::move(ap));
    exp.type().swap(tname);
    set_location(exp, tk);
    return true;
  }
  else if(t == TOK_OFFSETOF)
  {
    // __builtin_offsetof(type, member)
    cpp_tokent tk;
    lex.get_token(tk);
    if(lex.get_token(tk) != '(')
      return false;
    typet tname;
    if(!rTypeName(tname))
      return false;
    if(lex.get_token(tk) != ',')
      return false;
    // parse member designator as identifier(s) with . separators
    exp = exprt(ID_builtin_offsetof);
    exp.type() = typet(ID_size_t);
    exp.add(ID_type_arg).swap(tname);
    {
      exprt member(ID_designated_initializer);
      for(;;)
      {
        cpp_tokent mtk;
        if(!is_identifier(lex.LookAhead(0)))
          return false;
        lex.get_token(mtk);
        exprt desig(ID_member);
        desig.set(ID_component_name, mtk.data.get(ID_C_base_name));
        member.add_to_operands(std::move(desig));
        if(lex.LookAhead(0) != '.')
          break;
        lex.get_token(mtk);
      }
      exp.add(ID_designator).swap(member);
    }
    if(lex.get_token(tk) != ')')
      return false;
    set_location(exp, tk);
    return true;
  }
  else if(t == TOK_NOEXCEPT)
    return rNoexceptExpr(exp);
  else if(t == TOK_BIT_CAST)
  {
    // __builtin_bit_cast(type, expr)
    cpp_tokent tk;
    lex.get_token(tk);
    if(lex.get_token(tk) != '(')
      return false;
    typet tname;
    if(!rTypeName(tname))
      return false;
    if(lex.get_token(tk) != ',')
      return false;
    exprt val;
    if(!rExpression(val, false))
      return false;
    if(lex.get_token(tk) != ')')
      return false;
    exp = exprt(ID_bit_cast);
    exp.type() = tname;
    exp.add_to_operands(std::move(val));
    set_location(exp, tk);
    return true;
  }
  else if(t == TOK_REAL || t == TOK_IMAG)
  {
    // a GCC extension for complex floating-point arithmetic
    cpp_tokent tk;
    lex.get_token(tk);

    exprt unary;

    if(!rUnaryExpr(unary))
      return false;

    exp=exprt(t==TOK_REAL?ID_complex_real:ID_complex_imag);
    exp.add_to_operands(std::move(unary));
    set_location(exp, tk);
    return true;
  }
  else if(isAllocateExpr(t))
    return rAllocateExpr(exp);
  else
    return rPostfixExpr(exp);
}

/*
  throw.expression                                    [expr.throw]
  : THROW {assignment.expression}

  C++11 [except] (A.13)
*/
bool Parser::rThrowExpr(exprt &exp)
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rThrowExpr 0\n";
#endif

  if(lex.get_token(tk)!=TOK_THROW)
    return false;

  int t=lex.LookAhead(0);

  exp = side_effect_expr_throwt(irept(), typet(), source_locationt());
  set_location(exp, tk);

  if(t==':' || t==';')
  {
    // done
  }
  else
  {
    exprt e;

    if(!rExpression(e, false))
      return false;

    exp.add_to_operands(std::move(e));
  }

  return true;
}

/*
  typeid.expression                                   [expr.typeid]
  : TYPEID '(' expression ')'
  | TYPEID '(' type.id ')'

  C++11 [expr.typeid] (A.4)
*/
bool Parser::rTypeidExpr(exprt &exp)
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rTypeidExpr 0\n";
#endif

  if(lex.get_token(tk)!=TOK_TYPEID)
    return false;

  if(lex.LookAhead(0)=='(')
  {
    typet tname;
    exprt subexp;
    cpp_tokent op, cp;

    cpp_token_buffert::post pos=lex.Save();
    lex.get_token(op);
    if(rTypeName(tname))
    {
      if(lex.get_token(cp)==')')
      {
        // typeid(type-id): store the type-id so the type-checker can
        // identify the type whose std::type_info is requested.
        exp = exprt(ID_typeid);
        exp.add(ID_type_arg, tname);
        set_location(exp, tk);
        return true;
      }
    }

    lex.Restore(pos);
    lex.get_token(op);

    if(rExpression(subexp, false))
    {
      if(lex.get_token(cp)==')')
      {
        // typeid(expression): store the operand expression.  Per
        // [expr.typeid] a non-polymorphic operand is unevaluated and
        // only its static type is used.
        exp = exprt(ID_typeid);
        exp.add_to_operands(std::move(subexp));
        set_location(exp, tk);
        return true;
      }
    }

    lex.Restore(pos);
  }

  return false;
}

/*
  sizeof.expression                                   [expr.sizeof]
  : SIZEOF unary.expression
  | SIZEOF '(' type.id ')'
  | SIZEOF '...' '(' identifier ')'

  C++11 [expr.sizeof] (A.4)
*/

bool Parser::rSizeofExpr(exprt &exp)
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rSizeofExpr 0\n";
#endif

  if(lex.get_token(tk)!=TOK_SIZEOF)
    return false;

  if(lex.LookAhead(0)=='(')
  {
    typet tname;
    cpp_tokent op, cp;

    cpp_token_buffert::post pos=lex.Save();
    lex.get_token(op);

    if(rTypeName(tname))
    {
      if(lex.get_token(cp)==')')
      {
        exp=exprt(ID_sizeof);
        exp.add(ID_type_arg).swap(tname);
        set_location(exp, tk);
        return true;
      }
    }

    lex.Restore(pos);
  }
  else if(lex.LookAhead(0)==TOK_ELLIPSIS)
  {
    typet tname;
    cpp_tokent ell, op, cp;

    cpp_token_buffert::post pos2 = lex.Save();
    lex.get_token(ell);

    lex.get_token(op);

    if(rTypeName(tname))
    {
      if(lex.get_token(cp)==')')
      {
        exp=exprt(ID_sizeof);
        exp.add(ID_type_arg).swap(tname);
        // [expr.sizeof]/4: this is a sizeof... pack-size query, not a
        // sizeof(type); mark it so type-checking counts the pack
        // elements rather than computing a type size.
        exp.set("#sizeof_pack", true);
        set_location(exp, tk);
        return true;
      }
    }

    // C++11: sizeof...(pack) where pack is a non-type parameter pack
    lex.Restore(pos2);
    lex.get_token(ell); // re-consume ...
    lex.get_token(op);  // re-consume (

    {
      exprt pack_expr;
      if(rName(pack_expr))
      {
        if(lex.get_token(cp) == ')')
        {
          // [expr.sizeof]/4 + [temp.variadic]/10: a `sizeof...(P)` pack-size
          // query counts the elements of the pack P; this is independent of
          // whether P is a type or a NON-type parameter pack.  A non-type pack
          // (e.g. `template<unsigned... Vs>`) does not parse as a type-id
          // (rTypeName fails above), so its name is read with rName here.  Put
          // it in ID_type_arg (as the cpp_name it is) -- exactly as the
          // type-pack path does -- rather than as an OPERAND: an operand would
          // be type-checked as a value expression (collapsing the pack to a
          // single element / a stray constant) BEFORE the pack-size logic in
          // typecheck_expr_sizeof runs.  The type_arg path recognises the
          // `#sizeof_pack` marker and counts the pack from pack_size_map.
          exp = exprt(ID_sizeof);
          exp.add(ID_type_arg) = static_cast<irept &>(pack_expr);
          exp.set("#sizeof_pack", true);
          set_location(exp, tk);
          return true;
        }
      }
    }

    return false;
  }

  exprt unary;

  if(!rUnaryExpr(unary))
    return false;

  exp=exprt(ID_sizeof);
  exp.add_to_operands(std::move(unary));
  set_location(exp, tk);
  return true;
}

/*
  alignof.expression                                  [expr.alignof]
  : ALIGNOF '(' type.id ')'

  C++11 [expr.alignof] (A.4)
*/

bool Parser::rAlignofExpr(exprt &exp)
{
  cpp_tokent tk;

  if(lex.get_token(tk)!=TOK_ALIGNOF)
    return false;

  // GNU extension: `__alignof__' (also `__alignof') takes an expression as
  // well, also without parentheses, like sizeof ([expr.sizeof]/1); its
  // operand is unevaluated.  N5008 [expr.alignof]/1: `alignof' takes a
  // type-id only.
  const bool gnu_spelling = tk.text.size() >= 2 && tk.text[0] == '_' &&
                            tk.text[1] == '_' && tk.text != "__builtin_alignof";
  if(gnu_spelling)
  {
    if(lex.LookAhead(0) == '(')
    {
      typet tname;
      cpp_tokent op, cp;
      cpp_token_buffert::post pos = lex.Save();
      lex.get_token(op);
      if(rTypeName(tname) && lex.get_token(cp) == ')')
      {
        exp = exprt(ID_alignof);
        exp.add(ID_type_arg).swap(tname);
        set_location(exp, tk);
        return true;
      }
      lex.Restore(pos);
    }
    exprt operand;
    if(!rUnaryExpr(operand))
      return false;
    exp = exprt(ID_alignof);
    exp.add_to_operands(std::move(operand));
    set_location(exp, tk);
    return true;
  }

  typet tname;
  cpp_tokent op, cp;

  lex.get_token(op);

  if(!rTypeName(tname))
    return false;

  if(lex.get_token(cp)!=')')
    return false;

  exp=exprt(ID_alignof);
  exp.add(ID_type_arg).swap(tname);
  set_location(exp, tk);
  return true;
}

/*
  noexcept.expr
  : NOEXCEPT '(' comma.expression ')'

  C++11 [expr.unary.noexcept] (A.4)
*/
bool Parser::rNoexceptExpr(exprt &exp)
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rNoexceptExpr 0\n";
#endif

  if(lex.get_token(tk)!=TOK_NOEXCEPT)
    return false;

  if(lex.LookAhead(0) != '(')
    return false;

  exprt subexp;
  cpp_tokent op, cp;

  lex.get_token(op);

  if(!rCommaExpression(subexp))
    return false;

  if(lex.get_token(cp) != ')')
    return false;

  exp = exprt(ID_noexcept);
  exp.add_to_operands(std::move(subexp));
  set_location(exp, tk);
  return true;
}

bool Parser::isAllocateExpr(int t)
{
  if(t==TOK_SCOPE)
    t=lex.LookAhead(1);

  return t==TOK_NEW || t==TOK_DELETE;
}

/*
  new.expression                                      [expr.new]
  : '::'? NEW new.placement? new.type.id new.initializer?
  | '::'? NEW new.placement? '(' type.id ')' new.initializer?

  delete.expression                                   [expr.delete]
  : '::'? DELETE cast.expression
  | '::'? DELETE '[' ']' cast.expression

  C++11 [expr.new], [expr.delete] (A.4)
*/
bool Parser::rAllocateExpr(exprt &exp)
{
  cpp_tokent tk;
  irept head=get_nil_irep();

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rAllocateExpr 0\n";
#endif

  // N5008 [expr.new]/13, [expr.delete]/8: a unary `::' restricts the
  // search for the allocation or deallocation function to the global scope
  int t=lex.LookAhead(0);
  const bool global_scope = t == TOK_SCOPE;
  if(global_scope)
    lex.get_token(tk);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rAllocateExpr 1\n";
#endif

  t=lex.get_token(tk);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rAllocateExpr 2\n";
#endif

  if(t==TOK_DELETE)
  {
    exprt obj;

    if(lex.LookAhead(0)=='[')
    {
      lex.get_token(tk);

      if(lex.get_token(tk)!=']')
        return false;

      exp=exprt(ID_side_effect);
      exp.set(ID_statement, ID_cpp_delete_array);
    }
    else
    {
      exp=exprt(ID_side_effect);
      exp.set(ID_statement, ID_cpp_delete);
    }

    set_location(exp, tk);

    if(!rCastExpr(obj))
       return false;

    exp.add_to_operands(std::move(obj));
    if(global_scope)
      exp.set(ID_C_global_scope, true);

    return true;
  }
  else if(t==TOK_NEW)
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rAllocateExpr 3\n";
#endif

    exp=exprt(ID_side_effect);
    exp.set(ID_statement, ID_cpp_new);
    set_location(exp, tk);

    exprt arguments, initializer;

    if(!rAllocateType(arguments, exp.type(), initializer))
      return false;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rAllocateExpr 4\n";
#endif

    exp.add(ID_initializer).swap(initializer);
    exp.operands().swap(arguments.operands());
    if(global_scope)
      exp.set(ID_C_global_scope, true);
    return true;
  }
  else
    return false;
}

/*
  allocate.type
  : new.placement? type.specifier new.declarator? new.initializer?
  | new.placement? '(' type.id ')' new.initializer?

  new.placement                                       [expr.new]
  : '(' expression.list ')'

  new.initializer
  : '(' expression.list? ')'
  | braced.init.list

  C++11 [expr.new] (A.4)
*/

bool Parser::rAllocateType(
  exprt &arguments,
  typet &atype,
  exprt &initializer)
{
  if(lex.LookAhead(0)!='(')
  {
    atype.make_nil();
  }
  else
  {
    // reads the '('
    lex.get_token();

    // we may need to backtrack
    cpp_token_buffert::post pos=lex.Save();

    if(rTypeName(atype))
    {
      if(lex.get_token()==')')
      {
        // we have "( type.name )"

        if(lex.LookAhead(0)!='(')
        {
          if(!isTypeSpecifier())
            return true;
        }
        else if(rAllocateInitializer(initializer))
        {
          // the next token cannot be '('
          if(lex.LookAhead(0)!='(')
            return true;
        }
      }
    }

    // if we reach here, it's not '(' type.name ')',
    // and we have to process '(' function.arguments ')'.

    lex.Restore(pos);
    if(!rFunctionArguments(arguments))
      return false;

    if(lex.get_token()!=')')
      return false;
  }

  if(lex.LookAhead(0)=='(')
  {
    lex.get_token();

    typet tname;

    if(!rTypeName(tname))
      return false;

    if(lex.get_token()!=')')
      return false;

    atype.swap(tname);
  }
  else
  {
    typet tname;

    if(!rTypeSpecifier(tname, false))
      return false;

    if(!rNewDeclarator(tname))
      return false;

    atype.swap(tname);
  }

  if(lex.LookAhead(0)=='(')
  {
    if(!rAllocateInitializer(initializer))
      return false;
  }
  else if(lex.LookAhead(0)=='{')
  {
    // this is a C++11 extension
    if(!rInitializeExpr(initializer))
      return false;
    mark_direct_list_init(initializer);
  }

  return true;
}

/*
  new.declarator                                      [expr.new]
  : ptr.operator new.declarator?
  | noptr.new.declarator

  noptr.new.declarator
  : '[' expression ']' attribute.specifier.seq?
  | noptr.new.declarator '[' constant.expression ']' attribute.specifier.seq?

  C++11 [expr.new] (A.4)
*/
bool Parser::rNewDeclarator(typet &decl)
{
  if(lex.LookAhead(0)!='[')
    if(!optPtrOperator(decl))
      return false;

  while(lex.LookAhead(0)=='[')
  {
    cpp_tokent ob, cb;
    exprt expr;

    lex.get_token(ob);
    if(!rCommaExpression(expr))
      return false;

    if(lex.get_token(cb)!=']')
      return false;

    array_typet array_type(decl, expr);
    set_location(array_type, ob);

    decl.swap(array_type);
  }

  return true;
}

/*
  new.initializer                                     [expr.new]
  : '(' expression.list? ')'
  | braced.init.list

  C++11 [expr.new] (A.4)
*/
bool Parser::rAllocateInitializer(exprt &init)
{
  if(lex.get_token()!='(')
    return false;

  init.clear();

  // N5008 [expr.new]/24: `new T()` -- a new-initializer that is an
  // empty pair of parentheses -- VALUE-initializes, whereas `new T`
  // (no new-initializer) default-initializes.  Both leave the operand
  // list empty, so record the parentheses for the type checker.
  init.set(ID_C_value_initialization, true);

  if(lex.LookAhead(0)==')')
  {
    lex.get_token();
    return true;
  }

  for(;;)
  {
    exprt exp;
    if(!rInitializeExpr(exp))
      return false;

    init.add_to_operands(std::move(exp));

    if(lex.LookAhead(0)==TOK_ELLIPSIS)
    {
      lex.get_token();
      // N5008 [temp.variadic]/6.5: a pack expansion in a new-initializer's
      // expression-list (`::new(p) T(std::forward<Args>(args)...)`, the
      // shape of allocator construct behind the standard containers).  Mark
      // the just-parsed argument as a pack expansion, exactly as
      // rFunctionArguments does; previously the ellipsis was silently
      // discarded, so the pattern could not be expanded at instantiation
      // time and the enclosing body was dropped.
      if(!init.operands().empty())
        init.operands().back().set(ID_ellipsis, true);
    }

    if(lex.LookAhead(0)==',')
      lex.get_token();
    else if(lex.LookAhead(0)==')')
    {
      lex.get_token();
      break;
    }
    else
      return false;
  }

  return true;
}

/*
  postfix.expression                                  [expr.post]
  : primary.expression
  | postfix.expression '[' expression ']'
  | postfix.expression '[' braced.init.list ']'
  | postfix.expression '(' expression.list? ')'
  | simple.type.specifier '(' expression.list? ')'
  | typename.specifier '(' expression.list? ')'
  | simple.type.specifier braced.init.list
  | typename.specifier braced.init.list
  | postfix.expression '.' TEMPLATE? id.expression
  | postfix.expression '->' TEMPLATE? id.expression
  | postfix.expression '++'
  | postfix.expression '--'
  | DYNAMIC_CAST '<' type.id '>' '(' expression ')'
  | STATIC_CAST '<' type.id '>' '(' expression ')'
  | REINTERPRET_CAST '<' type.id '>' '(' expression ')'
  | CONST_CAST '<' type.id '>' '(' expression ')'
  | TYPEID '(' expression ')'
  | TYPEID '(' type.id ')'

  C++11 [expr.post] (A.4)
*/
bool Parser::rPostfixExpr(exprt &exp)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rPostfixExpr 0\n";
#endif

  int t0 = lex.LookAhead(0);

  if(
    t0 == TOK_DYNAMIC_CAST || t0 == TOK_STATIC_CAST ||
    t0 == TOK_REINTERPRET_CAST || t0 == TOK_CONST_CAST)
  {
    if(!rCppCastExpr(exp))
      return false;
  }
  else if(t0 == TOK_TYPEID)
  {
    if(!rTypeidExpr(exp))
      return false;
  }
  else if(!rPrimaryExpr(exp))
    return false;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rPostfixExpr 1\n";
#endif

  exprt e;
  cpp_tokent cp, op;
  int t2;

  for(;;)
  {
    // C++26 pack indexing: expr...[N]
    if(lex.LookAhead(0) == TOK_ELLIPSIS && lex.LookAhead(1) == '[')
    {
      lex.get_token(op); // consume ...
      lex.get_token(op); // consume [
      if(!rExpression(e, false))
        return false;
      if(lex.get_token(cp) != ']')
        return false;
      // Model as array subscript on the pack
      exprt left;
      left.swap(exp);
      exp = exprt(ID_index);
      exp.add_to_operands(std::move(left), std::move(e));
      exp.set(ID_ellipsis, true); // mark as pack indexing
      set_location(exp, op);
      continue;
    }

    // Template-id detection: when the expression is a name and the
    // next token is '<', try to parse template arguments. This handles
    // function template calls like align_it<sizeof(T) < 8 ? 2 : 1>(x)
    // where the '<' after the name starts template arguments, not a
    // comparison. Without this, the template-id would only be detected
    // in rRelationalExpr, which is too late for postfix operators like
    // function calls.
    if(lex.LookAhead(0) == '<')
    {
      exprt *name_expr = &exp;
      while((name_expr->id() == ID_address_of ||
             name_expr->id() == ID_dereference ||
             name_expr->id() == ID_member) &&
            name_expr->has_operands())
      {
        name_expr = &to_unary_expr(*name_expr).op();
      }

      if(name_expr->id() == ID_cpp_name)
      {
        // Check if the name is a template. Non-type names (variables,
        // non-type template parameters) followed by '<' should be
        // treated as less-than, not template arguments.
        const bool is_template_name =
          may_start_template_argument_list(*name_expr);

        if(is_template_name)
        {
          auto saved = lex.Save();
          irept args;
          if(rTemplateArgs(args))
          {
            int next = lex.LookAhead(0);
            if(next == '(' || next == '[' || next == '.' || next == ';')
            {
              // The component must have the shape rName/rVarNameCore
              // build (`template_args' holding `arguments'); the bare
              // argument list pushed here before was an id-less node the
              // type checker could not read, so libc++'s
              // `__align_it<sizeof(value_type) < __alignment ? ... : 1>(n)'
              // (basic_string::__recommend, reached through this retry
              // because the nested `<' defeats maybeTemplateArgs) lost its
              // body.
              irept component{ID_template_args};
              component.add(ID_arguments).swap(args);
              name_expr->get_sub().push_back(std::move(component));
              continue;
            }
          }
          lex.Restore(saved);
        }
      }
    }

    switch(lex.LookAhead(0))
    {
    case '[':
      lex.get_token(op);

      if(lex.LookAhead(0) == '{')
      {
        // C++11 initialisation expression in subscript
        if(!rInitializeExpr(e))
          return false;
      }
      else if(!rCommaExpression(e))
        return false;

      // N5008 [expr.sub]/1, [temp.variadic]/5.4: the expression-list of a
      // subscript may contain pack expansions (`m[a...]', `m[i, a...]').
      // Such a list is kept as an `arguments' node with the expanded
      // elements marked, as a call's argument list is (rFunctionArguments),
      // so that template instantiation expands it; the type checker passes
      // its elements to operator[].
      if(
        lex.LookAhead(0) == TOK_ELLIPSIS &&
        (lex.LookAhead(1) == ']' || lex.LookAhead(1) == ','))
      {
        exprt list{ID_arguments};
        std::function<void(exprt &)> flatten = [&](exprt &element)
        {
          if(element.id() == ID_comma && element.operands().size() == 2)
          {
            flatten(to_binary_expr(element).op0());
            flatten(to_binary_expr(element).op1());
          }
          else
            list.add_to_operands(std::move(element));
        };
        flatten(e);
        for(;;)
        {
          if(lex.LookAhead(0) == TOK_ELLIPSIS)
          {
            cpp_tokent ellipsis;
            lex.get_token(ellipsis);
            list.operands().back().set(ID_ellipsis, true);
          }
          if(lex.LookAhead(0) != ',')
            break;
          cpp_tokent comma;
          lex.get_token(comma);
          exprt element;
          if(!rExpression(element, false))
            return false;
          list.add_to_operands(std::move(element));
        }
        e = std::move(list);
      }

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rPostfixExpr 2\n";
#endif

      if(lex.get_token(cp)!=']')
        return false;

      {
        exprt left;
        left.swap(exp);

        exp=exprt(ID_index);
        exp.add_to_operands(std::move(left), std::move(e));
        set_location(exp, op);
      }
      break;

    case '(':
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rPostfixExpr 3\n";
#endif

      lex.get_token(op);
      if(!rFunctionArguments(e))
        return false;

      if(lex.get_token(cp)!=')')
        return false;

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rPostfixExpr 4\n";
#endif

      {
        // N5008 [temp.names]/3: `len<insert_offset>(0)' is a call of a
        // template-id only if `len' is a template; for a variable these are
        // two comparisons.  For an unqualified name the parser has not seen
        // declared, let the type checker decide (see cpp_cast_ambiguity.h);
        // only when no further postfix operator follows the call
        const bool ambiguous_template_id =
          exp.id() == ID_cpp_name && exp.get_sub().size() == 2 &&
          exp.get_sub()[0].id() == ID_name &&
          exp.get_sub()[1].id() == ID_template_args &&
          lookup_id(exp.get_sub()[0].get(ID_identifier)) == nullptr;

        side_effect_expr_function_callt fc(
          std::move(exp), {}, typet{}, source_locationt{});
        fc.arguments().reserve(e.operands().size());
        set_location(fc, op);

        Forall_operands(it, e)
          fc.arguments().push_back(*it);
        e.operands().clear(); // save some
        exp.swap(fc);

        const int next = lex.LookAhead(0);
        if(
          ambiguous_template_id && next != '(' && next != '[' && next != '.' &&
          next != TOK_ARROW && next != TOK_INCR && next != TOK_DECR &&
          next != TOK_ELLIPSIS)
        {
          exp.set(ID_C_ambiguous_template_id(), true);
          exp.set(ID_C_cast_ambiguity(), true);
        }
      }
      break;

    case TOK_INCR:
      lex.get_token(op);

      {
        side_effect_exprt tmp(ID_postincrement, typet(), source_locationt());
        tmp.add_to_operands(std::move(exp));
        set_location(tmp, op);
        exp.swap(tmp);
      }
      break;

    case TOK_DECR:
      lex.get_token(op);

      {
        side_effect_exprt tmp(
          ID_postdecrement, {std::move(exp)}, typet(), source_locationt());
        set_location(tmp, op);
        exp.swap(tmp);
      }
      break;

    case '.':
    case TOK_ARROW:
      t2=lex.get_token(op);

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rPostfixExpr 5\n";
#endif

      if(!rVarName(e))
        return false;

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rPostfixExpr 6\n";
#endif

      {
        exprt left;
        left.swap(exp);

        if(t2=='.')
          exp=exprt(ID_member);
        else // ARROW
          exp=exprt(ID_ptrmember);

        exp.add_to_operands(std::move(left));
        set_location(exp, op);
      }

      exp.add(ID_component_cpp_name).swap(e);

      break;

    default:
      return true;
    }
  }
}

/*
  c++cast.expr
  : (DYNAMIC_CAST | STATIC_CAST | REINTERPRET_CAST | CONST_CAST)
    '<' type.name '>' '(' comma.expression ')'

  C++11 [expr.post] (A.4)
*/
bool Parser::rCppCastExpr(exprt &expr)
{
  cpp_tokent tk;

  lex.get_token(tk);

  expr.id(irep_idt(tk.text));
  set_location(expr, tk);

  if(lex.get_token(tk) != '<')
    return false;

  typet tname;
  if(!rTypeName(tname))
    return false;

  if(lex.get_token(tk) != '>')
    return false;

  if(lex.get_token(tk) != '(')
    return false;

  exprt op;
  if(!rCommaExpression(op))
    return false;

  if(lex.get_token(tk) != ')')
    return false;

  expr.type().swap(tname);
  expr.add_to_operands(std::move(op));

  return true;
}

/*
  __uuidof( expression )
  __uuidof( type )
  This is a Visual Studio Extension.
*/

bool Parser::rMSCuuidof(exprt &expr)
{
  cpp_tokent tk;

  if(lex.get_token(tk)!=TOK_MSC_UUIDOF)
    return false;

  if(lex.get_token(tk)!='(')
    return false;

  {
    typet tname;
    cpp_tokent cp;

    cpp_token_buffert::post pos=lex.Save();

    if(rTypeName(tname))
    {
      if(lex.get_token(cp)==')')
      {
        expr=exprt(ID_msc_uuidof);
        expr.add(ID_type_arg).swap(tname);
        set_location(expr, tk);
        return true;
      }
    }

    lex.Restore(pos);
  }

  exprt unary;

  if(!rUnaryExpr(unary))
    return false;

  if(lex.get_token(tk)!=')')
    return false;

  expr=exprt(ID_msc_uuidof);
  expr.add_to_operands(std::move(unary));
  set_location(expr, tk);
  return true;
}

/*
  __if_exists ( identifier ) { token stream }
  __if_not_exists ( identifier ) { token stream }
*/

bool Parser::rMSC_if_existsExpr(exprt &expr)
{
  cpp_tokent tk1;

  lex.get_token(tk1);

  if(tk1.kind!=TOK_MSC_IF_EXISTS &&
     tk1.kind!=TOK_MSC_IF_NOT_EXISTS)
    return false;

  cpp_tokent tk2;

  if(lex.get_token(tk2)!='(')
    return false;

  exprt name;

  if(!rVarName(name))
    return false;

  if(lex.get_token(tk2)!=')')
    return false;

  if(lex.get_token(tk2)!='{')
    return false;

  exprt op;

  if(!rUnaryExpr(op))
    return false;

  if(lex.get_token(tk2)!='}')
    return false;

  expr=exprt(
    tk1.kind==TOK_MSC_IF_EXISTS?ID_msc_if_exists:
                                ID_msc_if_not_exists);

  expr.add_to_operands(std::move(name), std::move(op));

  set_location(expr, tk1);

  return true;
}

std::optional<codet> Parser::rMSC_if_existsStatement()
{
  cpp_tokent tk1;

  lex.get_token(tk1);

  if(tk1.kind != TOK_MSC_IF_EXISTS && tk1.kind != TOK_MSC_IF_NOT_EXISTS)
    return {};

  cpp_tokent tk2;

  if(lex.get_token(tk2)!='(')
    return {};

  exprt name;

  if(!rVarName(name))
    return {};

  if(lex.get_token(tk2)!=')')
    return {};

  if(lex.get_token(tk2)!='{')
    return {};

  code_blockt block;

  while(lex.LookAhead(0)!='}')
  {
    if(auto statement = rStatement())
      block.add(std::move(*statement));
    else
      return {};
  }

  if(lex.get_token(tk2)!='}')
    return {};

  codet code(
    tk1.kind == TOK_MSC_IF_EXISTS ? ID_msc_if_exists : ID_msc_if_not_exists);

  code.add_to_operands(std::move(name), std::move(block));

  set_location(code, tk1);

  return std::move(code);
}

/*
  __is_base_of ( base, derived )
  __is_convertible_to ( from, to )
  __is_class ( t )
  __is_... (t)
*/

bool Parser::rTypePredicate(exprt &expr)
{
  cpp_tokent tk;

  lex.get_token(tk);

  expr.id(irep_idt(tk.text));
  // MSVC's __is_assignable_no_precondition_check(T, U) is __is_assignable
  // without the completeness checks of its preconditions (the MSVC STL's
  // _Is_copy_assignable_no_precondition_check, [meta.unary.prop])
  if(expr.id() == "__is_assignable_no_precondition_check")
    expr.id("__is_assignable");
  set_location(expr, tk);

  typet tname1;
  typet tname2(ID_nil);

  switch(tk.kind)
  {
  // N5008 [dcl.name]/1: each argument is a type-id, which may name a function
  // type (`__is_function(void())')
  case TOK_UNARY_TYPE_PREDICATE:
    if(lex.get_token(tk)!='(')
      return false;
    if(!rTypeNameOrFunctionType(tname1))
      return false;
    if(lex.get_token(tk)!=')')
      return false;
    expr.add(ID_type_arg).swap(tname1);
    break;

  case TOK_BINARY_TYPE_PREDICATE:
  {
    if(lex.get_token(tk)!='(')
      return false;
    // The complete argument list, in order, each argument a `type' node
    // whose type may carry `ellipsis' for a pack expansion `Args...';
    // variadic traits (`__is_invocable(Fn, Args...)') need all of them.
    irept &type_args = expr.add("type_args");
    auto record_arg = [&](const typet &t, bool ellipsis)
    {
      exprt arg(ID_type);
      arg.type() = t;
      if(ellipsis)
        arg.type().set(ID_ellipsis, true);
      type_args.get_sub().push_back(std::move(arg));
    };
    if(!rTypeNameOrFunctionType(tname1))
      return false;
    bool ellipsis1 = false;
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk);
      ellipsis1 = true;
    }
    record_arg(tname1, ellipsis1);
    if(lex.LookAhead(0) == ',')
    {
      lex.get_token(tk);
      if(!rTypeNameOrFunctionType(tname2))
        return false;
      bool ellipsis2 = false;
      if(lex.LookAhead(0) == TOK_ELLIPSIS)
      {
        lex.get_token(tk);
        ellipsis2 = true;
      }
      record_arg(tname2, ellipsis2);
      // any additional type arguments (variadic traits)
      while(lex.LookAhead(0) == ',')
      {
        lex.get_token(tk);
        typet extra;
        if(!rTypeNameOrFunctionType(extra))
          return false;
        bool ellipsis = false;
        if(lex.LookAhead(0) == TOK_ELLIPSIS)
        {
          lex.get_token(tk);
          ellipsis = true;
        }
        record_arg(extra, ellipsis);
      }
    }
    if(lex.get_token(tk)!=')')
      return false;
    expr.add("type_arg1").swap(tname1);
    expr.add("type_arg2").swap(tname2);
    break;
  }

  default:
    UNREACHABLE;
  }

  return true;
}

/*
  lambda.expression                                   [expr.prim.lambda]
  : lambda.introducer lambda.declarator? compound.statement

  lambda.introducer
  : '[' lambda.capture? ']'

  lambda.capture
  : capture.default
  | capture.list
  | capture.default ',' capture.list

  capture.default: '&' | '='
  capture.list: capture (',' capture)*
  capture: simple.capture | init.capture
  simple.capture: identifier | '&' identifier | THIS

  lambda.declarator
  : '(' parameter.declaration.clause ')' MUTABLE?
    exception.specification? trailing.return.type?

  C++11 [expr.prim.lambda] (A.4)
*/
bool Parser::rLambdaExpr(exprt &exp)
{
  cpp_tokent tk;

  if(lex.get_token(tk) != '[')
    return false;

  exp = exprt("lambda");
  set_location(exp, tk);
  // N5008 [expr.prim.lambda.closure]/1: every lambda-expression has its own
  // closure type.  The type checker keys the closure it synthesises on this
  // number, not on the source line: the lexer records no column, so two
  // lambdas on one line (one-line class definitions, macros) shared a
  // closure and the second call ran the first lambda's body.
  exp.set("#lambda_uid", lambda_uid_counter++);

  // Parse lambda capture
  irept &capture = exp.add("lambda_capture");

  if(lex.LookAhead(0) != ']')
  {
    // capture-default: '&' or '='
    if(
      lex.LookAhead(0) == '&' &&
      (lex.LookAhead(1) == ']' || lex.LookAhead(1) == ','))
    {
      lex.get_token(tk);
      capture.set("default", "&");
      if(lex.LookAhead(0) == ',')
        lex.get_token(tk);
    }
    else if(
      lex.LookAhead(0) == '=' &&
      (lex.LookAhead(1) == ']' || lex.LookAhead(1) == ','))
    {
      lex.get_token(tk);
      capture.set("default", "=");
      if(lex.LookAhead(0) == ',')
        lex.get_token(tk);
    }

    // capture-list
    while(lex.LookAhead(0) != ']')
    {
      irept cap("capture");
      bool by_ref = false;

      if(lex.LookAhead(0) == '&')
      {
        lex.get_token(tk);
        by_ref = true;
      }

      // C++20 pack init-capture: [...x = args] or [&...x = args]
      bool is_pack = false;
      if(lex.LookAhead(0) == TOK_ELLIPSIS)
      {
        lex.get_token(tk);
        is_pack = true;
      }

      if(lex.LookAhead(0) == TOK_THIS)
      {
        lex.get_token(tk);
        cap.set("this", true);
      }
      else if(lex.LookAhead(0) == '*' && lex.LookAhead(1) == TOK_THIS)
      {
        // C++17 [*this]: by-copy capture of the enclosing object.
        lex.get_token(tk); // '*'
        lex.get_token(tk); // this
        cap.set("this", true);
        cap.set("star_this", true);
      }
      else if(is_identifier(lex.LookAhead(0)))
      {
        lex.get_token(tk);
        cap.set(ID_identifier, tk.data.get(ID_C_base_name));

        // C++14 init-capture: identifier '=' expression
        if(lex.LookAhead(0) == '=')
        {
          lex.get_token(tk);
          exprt init;
          if(!rExpression(init, false))
            return false;
          cap.add("init", init);
        }

        // C++17 pack expansion: [&args...] or [args...]
        if(lex.LookAhead(0) == TOK_ELLIPSIS)
        {
          lex.get_token(tk);
          is_pack = true;
        }
      }
      else
        return false;

      if(is_pack)
        cap.set("is_pack", true);

      if(by_ref)
        cap.set("by_ref", true);

      capture.get_sub().push_back(cap);

      if(lex.LookAhead(0) == ',')
        lex.get_token(tk);
      else
        break;
    }
  }

  if(lex.get_token(tk) != ']')
    return false;

  // C++20 template lambda: []<typename T>(T x) { ... }
  // N5008 [expr.prim.lambda.general]/6: a template-parameter-list makes the
  // lambda generic; it becomes the template-parameter-list of the closure
  // type's function call operator template ([expr.prim.lambda.closure]/4),
  // so its names are template parameters in the declarator and body.
  save_scopet lambda_template_scope(current_scope);
  if(lex.LookAhead(0) == '<')
  {
    const auto before_list = lex.Save();
    cpp_tokent lt;
    lex.get_token(lt);
    make_sub_scope("#lambda_template", new_scopet::kindt::TEMPLATE);
    irept template_parameters;
    if(
      rTempArgList(template_parameters) && lex.LookAhead(0) == '>' &&
      !template_parameters.get_sub().empty())
    {
      lex.get_token(tk);
      exp.add(ID_template_parameters).swap(template_parameters);
    }
    else
    {
      lex.Restore(before_list);
    }
  }
  if(lex.LookAhead(0) == '<')
  {
    lex.get_token(tk);
    // Skip until matching '>'
    int depth = 1;
    while(depth > 0)
    {
      int t = lex.get_token(tk);
      if(t == '<')
        ++depth;
      else if(t == '>')
        --depth;
      else if(t == 0) // EOF
        return false;
    }
  }

  // Optional lambda declarator: '(' params ')' mutable? exception-spec?
  //   trailing-return-type?
  if(lex.LookAhead(0) == '(')
  {
    lex.get_token(tk); // consume '('

    irept &params = exp.add("parameters");

    if(lex.LookAhead(0) != ')')
    {
      // Parse parameter declarations
      for(;;)
      {
        // C-style variadic: (int x, ...)
        if(lex.LookAhead(0) == TOK_ELLIPSIS)
        {
          lex.get_token(tk);
          break;
        }

        cpp_declarationt param_decl;
        if(!rArgDeclaration(param_decl))
          return false;

        params.get_sub().push_back(
          static_cast<irept &>(static_cast<exprt &>(param_decl)));

        if(lex.LookAhead(0) == ',')
          lex.get_token(tk);
        else
          break;
      }
    }

    if(lex.get_token(tk) != ')')
      return false;

    // N5008 [expr.prim.lambda.general]: lambda-specifier-seq -- any order
    // of `consteval', `constexpr', `mutable', `static' (C++23 P1169; MSVC's
    // STL uses `[](_Ty _Val) static { ... }' in every mode).  `static' makes
    // the call operator a static member function: no `this' -- which
    // this model does not distinguish for a captureless lambda.
    for(bool more = true; more;)
    {
      switch(lex.LookAhead(0))
      {
      case TOK_MUTABLE:
        lex.get_token(tk);
        // [expr.prim.lambda.closure]: a mutable lambda's operator() is
        // non-const.
        exp.set("mutable", true);
        break;
      case TOK_CONSTEXPR:
      case TOK_CONSTEVAL:
      case TOK_STATIC:
        lex.get_token(tk);
        break;
      default:
        more = false;
      }
    }

    // optional attributes (e.g., __attribute__((__always_inline__)))
    {
      typet discard;
      if(!optAttribute(discard))
        return false;
    }

    // optional exception specification
    optThrowDecl(exp.add(ID_exception_list));

    // optional trailing return type
    if(lex.LookAhead(0) == TOK_ARROW)
    {
      lex.get_token(tk);
      typet return_type;
      if(!rTypeName(return_type))
        return false;
      exp.add("return_type", return_type);
    }

    // C++20 requires clause on lambda: skip
    if(lex.LookAhead(0) == TOK_REQUIRES)
    {
      lex.get_token(tk);
      // requires(expr) or requires requires { ... }
      if(lex.LookAhead(0) == '(')
      {
        lex.get_token(tk);
        int depth = 1;
        while(depth > 0)
        {
          int t = lex.get_token(tk);
          if(t == '(')
            ++depth;
          else if(t == ')')
            --depth;
          else if(t == 0)
            return false;
        }
      }
      // requires requires { ... } — nested requires-expression
      if(lex.LookAhead(0) == TOK_REQUIRES)
      {
        exprt req_expr;
        if(!rPrimaryExpr(req_expr))
          return false;
      }
    }
  }

  // compound statement (body)
  if(auto body = rCompoundStatement())
  {
    exp.add("body", *body);
    return true;
  }

  return false;
}

/*
  primary.expression                                  [expr.prim]
  : literal
  | THIS
  | '(' expression ')'
  | id.expression
  | lambda.expression

  literal: integer | character | floating | string | boolean | pointer

  C++11 [expr.prim.general] (A.4).  The simple-type-specifier and
  typename-specifier forms of postfix-expression are also handled here
  when the type is followed by '(' or '{'.
*/
bool Parser::rPrimaryExpr(exprt &exp)
{
  cpp_tokent tk, tk2;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 0 "
            << lex.LookAhead(0) << ' ' << lex.current_token().text << '\n';
#endif

  switch(lex.LookAhead(0))
  {
  case TOK_INTEGER:
  case TOK_CHARACTER:
  case TOK_FLOATING:
    lex.get_token(tk);
    exp.swap(tk.data);
    set_location(exp, tk);

    // C++11 user-defined literals: 4_kb becomes operator""_kb(4)
    // Also handle standard library UDL suffixes (chrono: s, h, min, ms,
    // us, ns, d, y; complex: i, il, if).
    if(is_identifier(lex.LookAhead(0)))
    {
      cpp_tokent suffix_tk;
      lex.LookAhead(0, suffix_tk);
      // N5008 [lex.ext]/1, [lex.pptoken]/4.3: `64us' is one
      // pp-number, the user-defined-integer-literal `64' with ud-suffix
      // `us' (a user-defined-integer-literal has no integer-suffix).  The
      // shared C scanner takes `64u' as an integer literal with suffix
      // `u' and `s' as the next token; move such trailing suffix letters
      // back into the ud-suffix (libstdc++'s `__elapsed > 64us').
      std::string number_text = tk.text;
      std::string suffix_text = suffix_tk.text;
      if(tk.kind == TOK_INTEGER)
      {
        const bool is_hex = number_text.size() > 1 && number_text[0] == '0' &&
                            (number_text[1] == 'x' || number_text[1] == 'X');
        std::size_t end = number_text.size();
        while(end > 0 && std::strchr("uUlLzZ", number_text[end - 1]) &&
              !(is_hex && std::isxdigit(number_text[end - 1])))
        {
          --end;
        }
        if(end > 0 && end < number_text.size())
        {
          suffix_text = number_text.substr(end) + suffix_text;
          number_text.resize(end);
        }
      }
      bool is_udl = !suffix_text.empty() && suffix_text[0] == '_';
      if(
        !is_udl &&
        (suffix_text == "s" || suffix_text == "h" || suffix_text == "min" ||
         suffix_text == "ms" || suffix_text == "us" || suffix_text == "ns" ||
         suffix_text == "d" || suffix_text == "y" || suffix_text == "i" ||
         suffix_text == "il" || suffix_text == "if"))
      {
        is_udl = true;
      }
      if(is_udl)
      {
        lex.get_token(suffix_tk);
        if(number_text.size() != tk.text.size())
        {
          // the literal without the letters moved into the ud-suffix
          tk.text = number_text;
          source_locationt location = exp.source_location();
          exp = convert_integer_literal(number_text);
          exp.add_source_location() = location;
        }
        // Build cpp_name: operator + ""_suffix
        irept op_node(ID_operator);
        set_location(op_node, tk);
        irept suffix_node("\"\"" + suffix_text);
        set_location(suffix_node, tk);

        exprt name_expr(ID_cpp_name);
        name_expr.get_sub().push_back(op_node);
        name_expr.get_sub().push_back(suffix_node);
        set_location(name_expr, tk);

        // N5008 [lex.ext]/3-4: the form of the call (cooked, raw or
        // template) depends on the literal operators found; keep the
        // literal's spelling for cpp_typecheckt::user_defined_numeric_literal
        const bool is_numeric = tk.kind != TOK_CHARACTER;
        side_effect_expr_function_callt fc(
          std::move(name_expr), {std::move(exp)}, typet{}, source_locationt{});
        set_location(fc, tk);
        if(is_numeric)
        {
          fc.set(
            "#user_defined_literal",
            tk.kind == TOK_INTEGER ? ID_integer : ID_floatbv);
          fc.set("#literal_spelling", tk.text);
        }
        exp.swap(fc);
      }
    }

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 1\n";
#endif
    return true;

  case TOK_STRING:
    rString(tk);
    exp.swap(tk.data);
    set_location(exp, tk);

    // N5008 [lex.ext]/5, /8: a user-defined-string-literal `"abc"_suffix',
    // also one concatenated from several string-literals of which any may
    // have the ud-suffix (`"a"_x "bc"', `"a" "bc"_x'), is the call
    // `operator""_suffix(str, len)' with str the concatenation and len its
    // length in code units, excluding the terminating null character.  The
    // scanner concatenates the literals and records the suffix.
    if(exp.find(ID_C_ud_suffix).is_not_nil())
    {
      const std::string suffix = exp.get_string(ID_C_ud_suffix);
      exp.remove(ID_C_ud_suffix);

      irept op_node(ID_operator);
      set_location(op_node, tk);
      irept suffix_node("\"\"" + suffix);
      set_location(suffix_node, tk);

      exprt name_expr(ID_cpp_name);
      name_expr.get_sub().push_back(op_node);
      name_expr.get_sub().push_back(suffix_node);
      set_location(name_expr, tk);

      // a narrow (or UTF-8) literal is a string constant holding its code
      // units; any other one is an array constant including the terminator
      const std::size_t length = exp.id() == ID_string_constant
                                   ? exp.get(ID_value).size()
                                   : exp.operands().size() - 1;
      exprt len = from_integer(length, signed_int_type());
      set_location(len, tk);
      side_effect_expr_function_callt fc(
        std::move(name_expr),
        {std::move(exp), std::move(len)},
        typet{},
        source_locationt{});
      set_location(fc, tk);
      exp.swap(fc);
    }

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 2\n";
#endif
    return true;

  case TOK_THIS:
    lex.get_token(tk);
    exp = exprt("cpp-this");
    set_location(exp, tk);
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 3\n";
#endif
    return true;

  case TOK_TRUE:
    lex.get_token(tk);
    exp = typecast_exprt(true_exprt(), c_bool_type());
    set_location(exp, tk);
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 4\n";
#endif
    return true;

  case TOK_REQUIRES:
  {
    // C++20 requires expression
    lex.get_token(tk);
    // Optional parameter list: requires(T c) { ... }
    // Parse and store parameter declarations for evaluation.
    irept requires_params;
    if(lex.LookAhead(0) == '(')
    {
      auto param_saved = lex.Save();
      lex.get_token(tk); // consume '('
      // Try to parse parameter declarations
      bool parsed_params = true;
      while(lex.LookAhead(0) != ')' && lex.LookAhead(0) != 0)
      {
        typet param_type;
        if(!rTypeNameOrFunctionType(param_type))
        {
          parsed_params = false;
          break;
        }
        // Optional parameter name
        irep_idt param_name;
        if(is_identifier(lex.LookAhead(0)))
        {
          cpp_tokent name_tk;
          lex.get_token(name_tk);
          param_name = name_tk.data.get(ID_C_base_name);
        }
        irept param;
        param.add(ID_type).swap(param_type);
        if(!param_name.empty())
          param.set(ID_name, param_name);
        requires_params.get_sub().push_back(std::move(param));
        if(lex.LookAhead(0) == ',')
          lex.get_token(tk);
      }
      // N5008 [expr.prim.req.general]/1: the requirement-parameter-list is
      // a parameter-declaration-clause; a declarator such as `int (&b)[5]'
      // or `int (*fp)(int)' is not a type-id followed by a name (the
      // latter parses as an unnamed `int (*)(int)').  Parse the parameter
      // declarations properly when the simple form fails or leaves a
      // parameter unnamed.
      bool unnamed = false;
      for(const auto &param : requires_params.get_sub())
        unnamed |= param.get(ID_name).empty();
      if(!parsed_params || lex.LookAhead(0) != ')' || unnamed)
      {
        lex.Restore(param_saved);
        lex.get_token(tk); // consume '('
        requires_params.clear();
        parsed_params = true;
        while(lex.LookAhead(0) != ')' && lex.LookAhead(0) != 0)
        {
          cpp_declarationt declaration;
          if(
            !rArgDeclaration(declaration) ||
            declaration.declarators().size() != 1)
          {
            parsed_params = false;
            break;
          }
          const cpp_declaratort &declarator = declaration.declarators().front();
          typet param_type = declarator.merge_type(declaration.type());
          if(declarator.get_has_ellipsis())
            param_type.set(ID_ellipsis, true);
          irept param;
          param.add(ID_type).swap(param_type);
          const irep_idt param_name = declarator.name().get_base_name();
          if(!param_name.empty())
            param.set(ID_name, param_name);
          requires_params.get_sub().push_back(std::move(param));
          if(lex.LookAhead(0) == ',')
            lex.get_token(tk);
        }
      }
      if(parsed_params && lex.LookAhead(0) == ')')
      {
        lex.get_token(tk); // consume ')'
      }
      else
      {
        // Fallback: skip the parameter list
        lex.Restore(param_saved);
        lex.get_token(tk); // consume '('
        int depth = 1;
        while(depth > 0)
        {
          int t = lex.get_token(tk);
          if(t == '(')
            ++depth;
          else if(t == ')')
            --depth;
          else if(t == 0)
            return false;
        }
        requires_params.clear();
      }
    }
    if(lex.LookAhead(0) == '{')
    {
      // Try to parse a single nested requirement:
      // requires { requires <expr>; }
      auto saved = lex.Save();
      lex.get_token(tk); // consume '{'
      if(lex.LookAhead(0) == TOK_REQUIRES)
      {
        cpp_tokent req_tk;
        lex.get_token(req_tk); // consume inner 'requires'
        exprt nested_expr;
        if(rExpression(nested_expr, false) && lex.LookAhead(0) == ';')
        {
          lex.get_token(req_tk); // consume ';'
          if(lex.LookAhead(0) == '}')
          {
            lex.get_token(req_tk); // consume '}'
            exp = nested_expr;
            set_location(exp, tk);
            return true;
          }
        }
        // Nested requirement parse failed — restore and retry
        lex.Restore(saved);
        lex.get_token(tk); // re-consume outer '{'
      }
      // Parse the requires body as a sequence of requirements.
      lex.Restore(saved);
      lex.get_token(tk); // consume '{'
      {
        exprt result = typecast_exprt{true_exprt(), c_bool_type()};
        while(lex.LookAhead(0) != '}' && lex.LookAhead(0) != 0)
        {
          if(lex.LookAhead(0) == TOK_TYPENAME)
          {
            auto type_saved = lex.Save();
            cpp_tokent typename_tk;
            lex.get_token(typename_tk);
            typet type_name;
            if(rTypeName(type_name) && lex.LookAhead(0) == ';')
            {
              lex.get_token(typename_tk);
              exprt req{"type_requirement"};
              req.type() = c_bool_type();
              req.add(ID_type_arg).swap(type_name);
              result = and_exprt{std::move(result), std::move(req)};
              continue;
            }
            lex.Restore(type_saved);
          }
          if(lex.LookAhead(0) == TOK_REQUIRES)
          {
            auto req_saved = lex.Save();
            cpp_tokent req_tk;
            lex.get_token(req_tk);
            exprt nested;
            if(rExpression(nested, false) && lex.LookAhead(0) == ';')
            {
              lex.get_token(req_tk);
              result = and_exprt{std::move(result), std::move(nested)};
              continue;
            }
            // Concept check failed. Try rExpression.
            lex.Restore(req_saved);
            lex.get_token(req_tk); // consume 'requires'
            {
              exprt nested;
              if(rExpression(nested, false) && lex.LookAhead(0) == ';')
              {
                lex.get_token(req_tk);
                result = and_exprt{std::move(result), std::move(nested)};
                continue;
              }
            }
            lex.Restore(req_saved);
          }
          // Compound requirement: { expr } -> concept<type>; or { expr };
          if(lex.LookAhead(0) == '{')
          {
            auto compound_saved = lex.Save();
            cpp_tokent req_tk;
            lex.get_token(req_tk); // consume '{'
            exprt inner_expr;
            if(rExpression(inner_expr, false) && lex.LookAhead(0) == '}')
            {
              lex.get_token(req_tk); // consume '}'
              if(lex.LookAhead(0) == TOK_ARROW)
              {
                lex.get_token(req_tk); // consume '->'
                irept constraint_name;
                if(rName(constraint_name) && lex.LookAhead(0) == ';')
                {
                  lex.get_token(req_tk); // consume ';'
                  exprt compound{"compound_requirement"};
                  compound.type() = c_bool_type();
                  compound.add_to_operands(std::move(inner_expr));
                  compound.add("#constraint").swap(constraint_name);
                  result = and_exprt{std::move(result), std::move(compound)};
                  continue;
                }
              }
              else if(lex.LookAhead(0) == ';')
              {
                // { expr }; — simple requirement in braces
                lex.get_token(req_tk); // consume ';'
                exprt req{"simple_requirement"};
                req.type() = c_bool_type();
                req.add_to_operands(std::move(inner_expr));
                result = and_exprt{std::move(result), std::move(req)};
                continue;
              }
            }
            lex.Restore(compound_saved);
          }
          // Simple requirement: expr;
          {
            auto expr_saved = lex.Save();
            exprt simple_expr;
            if(rExpression(simple_expr, false) && lex.LookAhead(0) == ';')
            {
              cpp_tokent semi_tk;
              lex.get_token(semi_tk); // consume ';'
              exprt req{"simple_requirement"};
              req.type() = c_bool_type();
              req.add_to_operands(std::move(simple_expr));
              result = and_exprt{std::move(result), std::move(req)};
              continue;
            }
            lex.Restore(expr_saved);
          }
          // Skip unknown requirement
          {
            cpp_tokent skip_tk;
            int skip_depth = 0;
            while(lex.LookAhead(0) != 0)
            {
              if(lex.LookAhead(0) == '{' || lex.LookAhead(0) == '(')
                ++skip_depth;
              else if(lex.LookAhead(0) == '}' || lex.LookAhead(0) == ')')
              {
                if(skip_depth == 0)
                  break;
                --skip_depth;
              }
              else if(lex.LookAhead(0) == ';' && skip_depth == 0)
              {
                lex.get_token(skip_tk);
                break;
              }
              lex.get_token(skip_tk);
            }
          }
        }
        if(lex.LookAhead(0) == '}')
        {
          cpp_tokent close_tk;
          lex.get_token(close_tk);
        }
        exp = std::move(result);
        // Attach requires-expression parameters for evaluation
        if(!requires_params.get_sub().empty())
          exp.add("#requires_params").swap(requires_params);
      }
    }
    else
      exp = typecast_exprt{true_exprt(), c_bool_type()};
    set_location(exp, tk);
    return true;
  }

  case TOK_FALSE:
    lex.get_token(tk);
    exp = typecast_exprt(false_exprt(), c_bool_type());
    set_location(exp, tk);
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 5\n";
#endif
    return true;

  case TOK_NULLPTR:
    lex.get_token(tk);
    // as an exception, we set the width of pointer
    exp = null_pointer_exprt{pointer_type(typet(ID_nullptr))};
    set_location(exp, tk);
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 6\n";
#endif
    return true;

  case '(':
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 7\n";
#endif
    lex.get_token(tk);

    // the argument list of the call an enclosing ambiguous cast may be (see
    // cpp_cast_ambiguity.h)
    const bool group = cast_group_pending;
    cast_group_pending = false;

    // C++17 left fold expression: (... op expr)
    if(lex.LookAhead(0) == TOK_ELLIPSIS)
    {
      lex.get_token(tk2); // consume ...
      // The next token must be a binary operator
      cpp_tokent op_tk;
      lex.get_token(op_tk);
      exprt right;
      if(!rCastExpr(right))
        return false;
      if(lex.get_token(tk2) != ')')
        return false;
      // Store as left fold expression with operator
      irep_idt fold_op;
      switch(op_tk.kind)
      {
      case TOK_ANDAND:
        fold_op = ID_and;
        break;
      case TOK_OROR:
        fold_op = ID_or;
        break;
      case '+':
        fold_op = ID_plus;
        break;
      case '-':
        fold_op = ID_minus;
        break;
      case ',':
        fold_op = ID_comma;
        break;
      case '|':
        fold_op = ID_bitor;
        break;
      case '&':
        fold_op = ID_bitand;
        break;
      case '^':
        fold_op = ID_bitxor;
        break;
      case '*':
        fold_op = ID_mult;
        break;
      default:
        fold_op = irep_idt();
        break;
      }
      exprt fold("cpp_left_fold");
      fold.set("fold_op", fold_op);
      fold.add_to_operands(std::move(right));
      set_location(fold, op_tk);
      exp.swap(fold);
      if(group)
        exp.set(ID_C_cast_ambiguity_group(), "single");
      return true;
    }

    if(lex.LookAhead(0) == '{') // GCC extension
    {
      if(auto code = rCompoundStatement())
      {
        exp = exprt(ID_side_effect);
        exp.set(ID_statement, ID_statement_expression);
        set_location(exp, tk);
        exp.add_to_operands(std::move(*code));
      }
      else
        return false;

      if(lex.get_token(tk2)!=')')
        return false;
    }
    else
    {
      exprt exp2;

      if(!rCommaExpression(exp2))
        return false;

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 8\n";
#endif

      if(lex.get_token(tk2)!=')')
        return false;

      // N5008 [dcl.type.decltype]/1.3-1.5 distinguish an UNPARENTHESIZED
      // id-expression or member access (declared type) from `(x)' (T& for
      // an lvalue); record the parentheses on just those two shapes.
      if(exp2.id() == ID_cpp_name || exp2.id() == ID_member)
        exp2.set(ID_C_parenthesized, true);

      // see cpp_cast_ambiguity.h: the operators in parentheses form a region
      // of their own, and a comma expression in two pairs of parentheses is
      // a single argument
      const bool comma_in_parentheses =
        exp2.id() == ID_comma && exp2.get_bool(ID_C_parenthesized_comma());
      if(exp2.id() == ID_comma)
        exp2.set(ID_C_parenthesized_comma(), true);
      if(exp2.get_bool(ID_C_cast_ambiguity()))
      {
        exp2.remove(ID_C_cast_ambiguity());
        exp2.set(ID_C_cast_ambiguity_root(), true);
      }
      if(group)
      {
        exp2.set(
          ID_C_cast_ambiguity_group(),
          exp2.id() == ID_comma && !comma_in_parentheses ? "split" : "single");
      }

      exp.swap(exp2);
    }

    if(group && exp.id() == ID_side_effect)
      exp.set(ID_C_cast_ambiguity_group(), "single");

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 9\n";
#endif
    return true;
  }

  case TOK_UNARY_TYPE_PREDICATE:
  case TOK_BINARY_TYPE_PREDICATE:
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 11\n";
#endif
    return rTypePredicate(exp);

  case TOK_MSC_UUIDOF:
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 12\n";
#endif
    return rMSCuuidof(exp);

  // not quite appropriate: these allow more general
  // token streams, not just expressions
  case TOK_MSC_IF_EXISTS:
  case TOK_MSC_IF_NOT_EXISTS:
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 13\n";
#endif
    return rMSC_if_existsExpr(exp);

  case '[':
    return rLambdaExpr(exp);

  case TOK_CLANG_BUILTIN_CONVERTVECTOR:
  {
    // __builtin_convertvector(expr, type)
    lex.get_token(tk);
    if(lex.get_token(tk2) != '(')
      return false;
    exprt arg;
    if(!rExpression(arg, false))
      return false;
    if(lex.get_token(tk2) != ',')
      return false;
    typet target_type;
    if(!rTypeName(target_type))
      return false;
    if(lex.get_token(tk2) != ')')
      return false;
    exp = exprt{ID_clang_builtin_convertvector};
    exp.type() = target_type;
    exp.add_to_operands(std::move(arg));
    set_location(exp, tk);
    return true;
  }

  default:
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 14\n";
#endif
    {
      typet type;

      if(!optIntegralTypeOrClassSpec(type))
        return false;

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 15\n";
#endif

      if(type.is_not_nil() && lex.LookAhead(0)==TOK_SCOPE)
      {
        lex.get_token(tk);
        lex.get_token(tk);

        // TODO
      }
      else if(type.is_not_nil())
      {
#ifdef DEBUG
        std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 16\n";
#endif
        if(lex.LookAhead(0)=='{')
        {
          lex.LookAhead(0, tk);

          exprt exp2;
          if(!rInitializeExpr(exp2))
            return false;
          mark_direct_list_init(exp2);

          exp=exprt("explicit-constructor-call");
          exp.type().swap(type);
          exp.add_to_operands(std::move(exp2));
          set_location(exp, tk);
        }
        else if(lex.LookAhead(0)=='(')
        {
          lex.get_token(tk);

          exprt exp2;
          if(!rFunctionArguments(exp2))
            return false;

          if(lex.get_token(tk2)!=')')
            return false;

          exp=exprt("explicit-constructor-call");
          exp.type().swap(type);
          exp.operands().swap(exp2.operands());
          set_location(exp, tk);
        }
        else
          return false;
      }
      else
      {
        if(!rVarName(exp))
          return false;

        if(lex.LookAhead(0) == '{')
        {
          // C++11: name followed by braced-init-list is explicit type
          // conversion (simple-type-specifier braced-init-list)
          lex.LookAhead(0, tk);

          exprt exp2;
          if(!rInitializeExpr(exp2))
            return false;
          mark_direct_list_init(exp2);

          typet type2;
          type2.swap(exp);
          exp = exprt("explicit-constructor-call");
          exp.type().swap(type2);
          exp.add_to_operands(std::move(exp2));
          set_location(exp, tk);
        }
        else if(lex.LookAhead(0) == TOK_SCOPE)
        {
          lex.get_token(tk);

          // exp=new PtreeStaticUserStatementExpr(exp,
          //                        Ptree::Cons(new Leaf(tk), exp2));
          // TODO
        }
      }
    }
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rPrimaryExpr 17\n";
#endif

    return true;
  }
}

/*
  id.expression (in expression context)               [expr.prim]
  : unqualified.id
  | qualified.id

  Uses maybeTemplateArgs() to disambiguate '<' as template arguments
  vs. less-than operator.  If the name ends with a template type,
  the next token must be '(' or '{'.

  C++11 [expr.prim] (A.4)
*/
bool Parser::rVarName(exprt &name)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rVarName 0\n";
#endif

  if(rVarNameCore(name))
    return true;
  else
    return false;
}

bool Parser::rVarNameCore(exprt &name)
{
#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rVarNameCore 0\n";
#endif

  name = cpp_namet().as_expr();
  irept::subt &components=name.get_sub();

  if(lex.LookAhead(0)==TOK_TYPENAME)
  {
    cpp_tokent tk;
    lex.get_token(tk);
    name.set(ID_typename, true);
  }

  {
    cpp_tokent tk;
    lex.LookAhead(0, tk);
    set_location(name, tk);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rVarNameCore 1\n";
#endif

  bool template_keyword_seen = false;

  for(;;)
  {
    cpp_tokent tk;

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rVarNameCore 1.1 "
              << lex.LookAhead(0)
              << '\n';
#endif

    switch(lex.LookAhead(0))
    {
    case TOK_TEMPLATE:
      // this may be a template member function, for example
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rVarNameCore 2\n";
#endif
      lex.get_token(tk);
      template_keyword_seen = true;
      // Skip template token, next will be identifier
      if(!is_identifier(lex.LookAhead(0)) && lex.LookAhead(0) != TOK_OPERATOR)
        return false;
      break;

    case TOK_GCC_IDENTIFIER:
    case TOK_MSC_IDENTIFIER:
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rVarNameCore 3\n";
#endif

      lex.get_token(tk);
      components.push_back(cpp_namet::namet(tk.data.get(ID_C_base_name)));
      set_location(components.back(), tk);

      {
        // may be followed by template arguments, but only if the
        // identifier could be a type or template name.
        // When the identifier is a known template but maybeTemplateArgs()
        // fails (e.g., non-type args containing '<' that confuse the
        // balanced-bracket heuristic), we still attempt rTemplateArgs
        // with save/restore.  In expression context, an identifier
        // immediately after '>' indicates a declaration (e.g.,
        // unique_lock<T> var), not a template-id expression, so we
        // reject that case to avoid stealing tokens from the
        // declaration parser.
        // N5008 [temp.names]/3: `a < b || a > (c)' with a variable a
        const bool comparisons =
          components.size() == 1 && !template_keyword_seen &&
          lex.LookAhead(0) == '<' &&
          lookup_id(tk.data.get(ID_C_base_name)) == nullptr &&
          logical_operator_before_closing_angle();
        bool try_template_args =
          !comparisons &&
          (maybeTemplateArgs() && MaybeTypeNameOrClassTemplate(tk));
        if(!try_template_args && !comparisons && lex.LookAhead(0) == '<')
        {
          irep_idt id = tk.data.get(ID_C_base_name);
          if(!id.empty())
          {
            new_scopet *s = lookup_id(id);
            if(s != nullptr && s->is_template())
              try_template_args = true;
          }
          // Speculatively try template args for unknown identifiers
          // inside class/template scope (forward-referenced member
          // variable templates like __ptr_to_nonvolatile<T>).
          if(!try_template_args)
          {
            cpp_token_buffert::post spec_pos = lex.Save();
            irept spec_args;
            if(rTemplateArgs(spec_args))
            {
              int next = lex.LookAhead(0);
              if(
                next == TOK_ANDAND || next == TOK_OROR || next == ')' ||
                next == ';' || next == ',' || next == ':' || next == '?' ||
                next == TOK_SHIFTRIGHT || next == TOK_EQ || next == TOK_NE)
              {
                try_template_args = true;
              }
              else if(
                next == TOK_SCOPE && components.size() >= 2 &&
                components[components.size() - 2].id() == ID_scope_resolution)
              {
                // A speculative `<...>` immediately followed by `::` where
                // the
                // name is itself a QUALIFIED member (preceded by `::`) is a
                // nested-name-specifier `Qual::member<...>::...`
                // ([temp.names])
                // -- it can only be a template-id, never a `<`/`>` comparison
                // chain.  This is the `C<int>::al<char>::value` shape.  The
                // qualification requirement keeps unqualified names (e.g. a
                // `foo<...>::bar` where `foo` is a value in a comparison, or
                // concept/requires expressions) on the conservative path.
                try_template_args = true;
              }
            }
            lex.Restore(spec_pos);
          }
        }
        if(try_template_args)
        {
          // For qualified names where the member is not found by
          // lookup, treat '<' as less-than per [temp.names]/3
          // only when the qualifier is dependent.
          bool is_dependent_member = false;
          if(!template_keyword_seen && components.size() >= 2)
          {
            irep_idt mid = tk.data.get(ID_C_base_name);
            new_scopet *mfound = lookup_id(mid);
            if(mfound == nullptr)
            {
              for(std::size_t i = components.size(); i >= 2; --i)
              {
                if(components[i - 1].id() != ID_scope_resolution)
                  continue;

                if(i >= 2 && components[i - 2].id() == ID_template_args)
                {
                  // [temp.dep.type]/10.11, [temp.names]/3.2: a template-id
                  // qualifier makes the member dependent ONLY when its
                  // arguments involve a template parameter.  A concrete
                  // instantiation such as `C<int>::` is not dependent, so the
                  // member's `<` opens a template-argument list.  (Mirrors
                  // rName; without this the member of a concrete
                  // class-template-id -- the shape of
                  // `C<int>::al<char>::value` -- was wrongly treated as
                  // dependent and `<` parsed as less-than.)
                  const irept &qtargs = components[i - 2].find(ID_arguments);
                  for(const auto &qarg : qtargs.get_sub())
                  {
                    irep_idt aid;
                    if(qarg.id() == ID_name)
                      aid = qarg.get(ID_identifier);
                    else if(qarg.id() == ID_cpp_name)
                    {
                      if(!qarg.get_sub().empty())
                        aid = qarg.get_sub().front().get(ID_identifier);
                    }
                    else if(qarg.id() == ID_type || qarg.id() == ID_ambiguous)
                    {
                      const irept &qt = qarg.find(ID_type);
                      if(qt.id() == ID_cpp_name && !qt.get_sub().empty())
                        aid = qt.get_sub().front().get(ID_identifier);
                      else if(
                        qt.id() == ID_merged_type && !qt.get_sub().empty())
                      {
                        const irept &qfirst = qt.get_sub().front();
                        if(
                          qfirst.id() == ID_cpp_name &&
                          !qfirst.get_sub().empty())
                          aid = qfirst.get_sub().front().get(ID_identifier);
                      }
                    }
                    if(!aid.empty())
                    {
                      new_scopet *afound = lookup_id(aid);
                      if(
                        afound != nullptr &&
                        afound->kind ==
                          new_scopet::kindt::TYPE_TEMPLATE_PARAMETER)
                      {
                        is_dependent_member = true;
                        break;
                      }
                    }
                  }
                  break;
                }

                if(components[i - 2].id() == ID_name)
                {
                  irep_idt qid = components[i - 2].get(ID_identifier);
                  new_scopet *qfound = lookup_id(qid);
                  if(
                    qfound != nullptr &&
                    qfound->kind == new_scopet::kindt::TYPE_TEMPLATE_PARAMETER)
                  {
                    is_dependent_member = true;
                  }
                }
                break;
              }
            }
          }

          if(!is_dependent_member)
          {
            cpp_token_buffert::post pos = lex.Save();

#ifdef DEBUG
            std::cout << std::string(__indent, ' ')
                      << "Parser::rVarNameCore 4\n";
#endif

            irept args;
            if(!rTemplateArgs(args))
            {
              lex.Restore(pos);
              return true;
            }

            // In expression context, a plain identifier after '>'
            // means this is really a declaration (e.g.,
            // unique_lock<T> var{...}), not a template-id expression.
            // Restore and let the declaration parser handle it.
            if(
              is_identifier(lex.LookAhead(0)) &&
              lex.LookAhead(0) != TOK_OPERATOR)
            {
              lex.Restore(pos);
              return true;
            }

            components.push_back(irept(ID_template_args));
            components.back().add(ID_arguments).swap(args);
          }
          template_keyword_seen = false;
        }
      } // end of template-args block

      if(!moreVarName())
        return true;
      break;

    case TOK_SCOPE:
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rVarNameCore 5\n";
#endif

      lex.get_token(tk);
      components.push_back(irept(ID_scope_resolution));
      set_location(components.back(), tk);
      break;

    case '~':
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rVarNameCore 6\n";
#endif

      lex.get_token(tk);

      if(!is_identifier(lex.LookAhead(0)))
        return false;

      components.push_back(irept("~"));
      set_location(components.back(), tk);
      break;

    case TOK_OPERATOR:
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rVarNameCore 7\n";
#endif

      lex.get_token(tk);

      components.push_back(irept(ID_operator));
      set_location(components.back(), tk);

      {
        irept op;
        if(!rOperatorName(op))
          return false;

        components.push_back(op);
      }

      // Check for template arguments after operator name
      // (e.g., .template operator()<Args>())
      if(template_keyword_seen && lex.LookAhead(0) == '<')
      {
        irept args;
        cpp_token_buffert::post pos = lex.Save();
        if(rTemplateArgs(args))
        {
          components.push_back(irept(ID_template_args));
          components.back().add(ID_arguments).swap(args);
        }
        else
          lex.Restore(pos);
      }
      return true;

    case TOK_DECLTYPE:
      // C++11: decltype(expr)::member
      lex.get_token(tk);
      {
        components.push_back(typet{ID_decltype});
        set_location(components.back(), tk);

        if(lex.get_token(tk) != '(')
          return false;

        exprt expr;
        if(!rCommaExpression(expr))
          return false;

        if(lex.get_token(tk) != ')')
          return false;

        components.back().add(ID_expr_arg).swap(expr);

        if(lex.LookAhead(0) != TOK_SCOPE)
          return false;
      }
      break;

    default:
      return false;
    }
  }
}

bool Parser::moreVarName()
{
  if(lex.LookAhead(0)==TOK_SCOPE)
  {
    int t=lex.LookAhead(1);
    if(is_identifier(t) || t == '~' || t == TOK_OPERATOR || t == TOK_TEMPLATE)
      return true;
  }

  return false;
}

/*
  template.args (in expression context)               [temp.names]
  : '<' template.argument.list? '>'

  Nesting-aware: tracks '<>' depth and parenthesized sub-expressions.
  Returns true only when a matching '>' is found and followed by a
  valid follow token ('::', '(', ')', '{', ',', ';').

  C++11 [temp.names] (A.12)
*/
bool Parser::maybeTemplateArgs()
{
  int i=0;
  int t=lex.LookAhead(i++);

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::maybeTemplateArgs 0\n";
#endif

  if(t=='<')
  {
    int n = 1;
    for(;;)
    {
      int u=lex.LookAhead(i++);
      if(u=='\0' || u==';' || u=='}')
        return false;
      else if(u == '{')
      {
        // C++20: brace-init-list in template args (e.g., Type{val})
        // Balance braces only if preceded by an identifier (type name)
        int prev = lex.LookAhead(i - 2);
        if(is_identifier(prev) || prev == '>')
        {
          int m = 1;
          while(m > 0)
          {
            int v = lex.LookAhead(i++);
            if(v == '{')
              ++m;
            else if(v == '}')
              --m;
            else if(v == '\0' || v == ';')
              return false;
          }
        }
        else
          return false;
      }
      else if(u == '<')
        ++n;
      else if(u=='>')
        --n;
      else if(u=='(')
      {
        int m=1;
        while(m>0)
        {
          int v = lex.LookAhead(i++);
          if(v=='(')
            ++m;
          else if(v==')')
            --m;
          else if(v == '{')
          {
            // Brace-init inside parens (e.g., Type{val})
            int b = 1;
            while(b > 0)
            {
              int w = lex.LookAhead(i++);
              if(w == '{')
                ++b;
              else if(w == '}')
                --b;
              else if(w == '\0' || w == ';')
                return false;
            }
          }
          else if(v=='\0' || v==';' || v=='}')
            return false;
        }
      }
      else if(u == TOK_SHIFTRIGHT && n >= 2)
        n -= 2;

      if(n == 0)
        break;
    }

    t = lex.LookAhead(i);
    return t == TOK_SCOPE || t == '(' || t == ')' || t == '{' || t == ';' ||
           t == ',' || t == '?';
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::maybeTemplateArgs 7\n";
#endif

  return false;
}

/*
  function.body                                       [dcl.fct.def]
  : ctor.initializer? compound.statement
  | function.try.block
  | '=' DEFAULT ';'
  | '=' DELETE ';'

  C++11 [dcl.fct.def] (A.7)
*/

/// Parse C++26 contract attributes: pre(expr) and post(name: expr).
/// Attaches parsed contracts to the function type as ID_C_spec_requires
/// and ID_C_spec_ensures, matching the C front-end contract IR.
bool Parser::rContractAttributes(typet &type)
{
  // Parse pre/post contract attributes in all C++ modes (CBMC extension).
  // In standard C++, these are C++26 features, but CBMC supports them
  // as an extension for verification in any C++ standard mode.

  for(;;)
  {
    cpp_tokent pk;
    int t = lex.LookAhead(0, pk);
    if(!is_identifier(t))
      break;

    irep_idt name = pk.data.get(ID_C_base_name);
    if(name == "pre")
    {
      lex.get_token(pk);
      if(lex.get_token(pk) != '(')
        return false;

      exprt expr;
      if(!rExpression(expr, false))
        return false;

      if(lex.get_token(pk) != ')')
        return false;

      static_cast<exprt &>(type.add(ID_C_spec_requires))
        .operands()
        .push_back(std::move(expr));
    }
    else if(name == "post")
    {
      lex.get_token(pk);
      if(lex.get_token(pk) != '(')
        return false;

      // Check for optional "name:" return value binding
      irep_idt return_value_name;
      cpp_tokent id_tk;
      if(is_identifier(lex.LookAhead(0, id_tk)) && lex.LookAhead(1) == ':')
      {
        return_value_name = id_tk.data.get(ID_C_base_name);
        lex.get_token(id_tk); // consume identifier
        lex.get_token(id_tk); // consume ':'
      }

      exprt expr;
      if(!rExpression(expr, false))
        return false;

      if(lex.get_token(pk) != ')')
        return false;

      // Replace the named return value with __CPROVER_return_value
      if(!return_value_name.empty())
      {
        std::function<void(exprt &)> replace_return_value = [&](exprt &e)
        {
          // At parse time, identifiers are cpp_name with a single
          // "name" sub-element.
          if(
            e.id() == ID_cpp_name && e.get_sub().size() == 1 &&
            e.get_sub().front().id() == ID_name &&
            e.get_sub().front().get(ID_identifier) == return_value_name)
          {
            e.get_sub().front().set(
              ID_identifier, CPROVER_PREFIX "return_value");
          }
          for(auto &op : e.operands())
            replace_return_value(op);
        };
        replace_return_value(expr);
        // for the property's description ([dcl.contract.res]/1)
        expr.set("#contract_result_name", return_value_name);
      }

      static_cast<exprt &>(type.add(ID_C_spec_ensures))
        .operands()
        .push_back(std::move(expr));
    }
    else
    {
      break;
    }
  }

  return true;
}

bool Parser::rFunctionBody(cpp_declaratort &declarator)
{
  // The following is an extension in GCC,
  // ARMCC, CodeWarrior...

  if(lex.LookAhead(0)=='{' &&
     lex.LookAhead(1)==TOK_ASM_STRING)
  {
    cpp_tokent ob, tk, cb;
    lex.get_token(ob);

    codet body=code_blockt();
    set_location(body, ob);

    lex.get_token(tk);
    // TODO: add to body

    if(lex.get_token(cb)!='}')
      return false;

    declarator.value()=body;
    return true;
  }
  else
  {
    // this is for the benefit of set_location; a function body may be
    // nested in another one (a member function of a local class), whose
    // remaining statements are again in the enclosing function
    const cpp_namet &cpp_name=declarator.name();
    const irep_idt enclosing_function = current_function;
    current_function=cpp_name.get_base_name();

    // N5008 [temp.dep.type]/1.2, /1.4: in the definition of a member of a
    // class template, the class named by the declarator-id's
    // nested-name-specifier is the current instantiation
    // (names_member_of_type_template_parameter)
    const std::size_t enclosing_qualifiers = definition_qualifier_names.size();
    const auto &name_sub = cpp_name.get_sub();
    for(std::size_t i = 0; i + 1 < name_sub.size(); ++i)
    {
      if(name_sub[i].id() == ID_name)
        definition_qualifier_names.push_back(name_sub[i].get(ID_identifier));
    }

    auto body = rCompoundStatement();
    definition_qualifier_names.resize(enclosing_qualifiers);
    current_function = enclosing_function;
    if(!body)
      return false;
    declarator.value() = std::move(*body);

    return true;
  }
}

/*
  compound.statement                                  [stmt.block]
  : '{' statement.seq? '}'

  C++11 [stmt.block] (A.5)
*/
std::optional<codet> Parser::rCompoundStatement()
{
  cpp_tokent ob, cb;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rCompoundStatement 1\n";
#endif

  if(lex.get_token(ob)!='{')
    return {};

  // N5008 [basic.scope.block]/1: a compound statement is a block scope.  The
  // names it declares were entered into the enclosing scope, so a typedef in
  // a function body (libstdc++'s `typedef _CharT char_type;' in
  // __istream_extract) made `char_type' a type name everywhere after it, and
  // `array_typet a(char_type, infinity_exprt(char_type))' with a variable
  // char_type a function declaration (CBMC's own string_refinement.cpp).
  save_scopet saved_scope(current_scope);
  make_sub_scope(current_scope->get_anon_id(), new_scopet::kindt::BLOCK);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rCompoundStatement 2\n";
#endif

  code_blockt statement;
  set_location(statement, ob);

  while(lex.LookAhead(0)!='}')
  {
    if(auto statement2 = rStatement())
      statement.add(std::move(*statement2));
    else
    {
      if(!SyntaxError())
        return {}; // too many errors

      SkipTo('}');
      lex.get_token(cb);
      return std::move(statement); // error recovery
    }
  }

  if(lex.get_token(cb)!='}')
    return {};

  return std::move(statement);
}

/*
  statement                                           [gram.stmt]
  : labeled.statement
  | attribute.specifier.seq? expression.statement
  | attribute.specifier.seq? compound.statement
  | attribute.specifier.seq? selection.statement
  | attribute.specifier.seq? iteration.statement
  | attribute.specifier.seq? jump.statement
  | declaration.statement
  | attribute.specifier.seq? try.block

  labeled.statement
  : attribute.specifier.seq? identifier ':' statement
  | attribute.specifier.seq? CASE constant.expression ':' statement
  | attribute.specifier.seq? DEFAULT ':' statement

  jump.statement
  : BREAK ';'
  | CONTINUE ';'
  | RETURN expression? ';'
  | RETURN braced.init.list ';'
  | GOTO identifier ';'

  C++11 [stmt.stmt] (A.5).  Also handles USING declarations and
  STATIC_ASSERT in statement context.
*/
std::optional<codet> Parser::rStatement()
{
  cpp_tokent tk1, tk2, tk3;
  int k;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rStatement 0 "
            << lex.LookAhead(0) << '\n';
#endif

  switch(k=lex.LookAhead(0))
  {
  case '{':
    return rCompoundStatement();

  case TOK_TYPEDEF:
    return rTypedefStatement();

  case TOK_IF:
    return rIfStatement();

  case TOK_SWITCH:
    return rSwitchStatement();

  case TOK_WHILE:
    return rWhileStatement();

  case TOK_DO:
    return rDoStatement();

  case TOK_FOR:
    return rForStatement();

  case TOK_TRY:
    return rTryStatement();

  case TOK_MSC_TRY:
    return rMSC_tryStatement();

  case TOK_MSC_LEAVE:
    return rMSC_leaveStatement();

  case TOK_BREAK:
  case TOK_CONTINUE:
  {
    lex.get_token(tk1);

    codet statement(k == TOK_BREAK ? ID_break : ID_continue);
    set_location(statement, tk1);

    if(lex.get_token(tk2)!=';')
      return {};

    return std::move(statement);
  }
  case TOK_RETURN:
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rStatement RETURN 0\n";
#endif

    lex.get_token(tk1);

    code_frontend_returnt statement;
    set_location(statement, tk1);

    if(lex.LookAhead(0)==';')
    {
#ifdef DEBUG
      std::cout << std::string(__indent, ' ')
                << "Parser::rStatement RETURN 1\n";
#endif
      lex.get_token(tk2);
    }
    else
    {
#ifdef DEBUG
      std::cout << std::string(__indent, ' ')
                << "Parser::rStatement RETURN 2\n";
#endif

      if(lex.LookAhead(0) == '{')
      {
        if(!rInitializeExpr(statement.return_value()))
          return {};
      }
      else if(!rCommaExpression(statement.return_value()))
        return {};

#ifdef DEBUG
      std::cout << std::string(__indent, ' ')
                << "Parser::rStatement RETURN 3\n";
#endif

      if(lex.get_token(tk2) != ';')
        return {};
    }

    return std::move(statement);
  }
  // C++20 co_return: treat as return for verification purposes
  case TOK_CO_RETURN:
  {
    lex.get_token(tk1);

    // [stmt.return.coroutine]: the type checker reports coroutines as
    // unsupported
    codet statement("co_return");
    set_location(statement, tk1);

    if(lex.LookAhead(0) == ';')
    {
      lex.get_token(tk2);
    }
    else
    {
      exprt operand;
      if(lex.LookAhead(0) == '{')
      {
        if(!rInitializeExpr(operand))
          return {};
      }
      else if(!rCommaExpression(operand))
        return {};

      if(lex.get_token(tk2) != ';')
        return {};
      statement.add_to_operands(std::move(operand));
    }

    return std::move(statement);
  }
  case TOK_GOTO:
  {
    lex.get_token(tk1);

    // GNU extension: the computed goto `goto *expression;', whose operand
    // is (as for the C front-end) the dereference
    if(lex.LookAhead(0) == '*')
    {
      exprt destination;
      if(!rCommaExpression(destination))
        return {};
      if(lex.get_token(tk3) != ';')
        return {};
      codet statement{ID_gcc_computed_goto, {std::move(destination)}};
      set_location(statement, tk1);
      return std::move(statement);
    }

    if(!is_identifier(lex.get_token(tk2)))
      return {};

    if(lex.get_token(tk3)!=';')
      return {};

    code_gotot statement(tk2.data.get(ID_C_base_name));
    set_location(statement, tk1);

    return std::move(statement);
  }
  case TOK_CASE:
    {
      lex.get_token(tk1);

      exprt case_expr;
      if(!rExpression(case_expr, false))
        return {};

      if(lex.LookAhead(0)==TOK_ELLIPSIS)
      {
        // This is a gcc extension for case ranges.
        // Should really refuse in non-GCC modes.
        lex.get_token(tk2);

        exprt range_end;
        if(!rExpression(range_end, false))
          return {};

        if(lex.get_token(tk2)!=':')
          return {};

        if(auto statement2 = rStatement())
        {
          code_gcc_switch_case_ranget code(
            std::move(case_expr), std::move(range_end), std::move(*statement2));
          set_location(code, tk1);
          return std::move(code);
        }
        else
          return {};
      }
      else
      {
        if(lex.get_token(tk2)!=':')
          return {};

        if(auto statement2 = rStatement())
        {
          code_switch_caset statement(
            std::move(case_expr), std::move(*statement2));
          set_location(statement, tk1);
          return std::move(statement);
        }
        else
          return {};
      }
    }

  case TOK_DEFAULT:
    {
      lex.get_token(tk1);

      if(lex.get_token(tk2)!=':')
        return {};

      if(auto statement2 = rStatement())
      {
        code_switch_caset statement(exprt{}, std::move(*statement2));
        statement.set_default();
        set_location(statement, tk1);
        return std::move(statement);
      }
      else
        return {};
    }

  case TOK_GCC_ASM:
    return rGCCAsmStatement();

  case TOK_MSC_ASM:
    return rMSCAsmStatement();

  case TOK_MSC_IF_EXISTS:
  case TOK_MSC_IF_NOT_EXISTS:
    return rMSC_if_existsStatement();

  case TOK_GCC_IDENTIFIER:
  case TOK_MSC_IDENTIFIER:
  {
    // N5008 [stmt.contract.assert]: assertion-statement:
    //   contract_assert attribute-specifier-seq? ( conditional-expression ) ;
    // contract_assert is a keyword of C++26 only ([lex.key]).
    cpp_tokent name_tk;
    if(
      config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP26 &&
      is_identifier(lex.LookAhead(0, name_tk)) &&
      name_tk.data.get(ID_C_base_name) == "contract_assert" &&
      lex.LookAhead(1) == '(')
    {
      lex.get_token(tk1);
      lex.get_token(tk2); // (
      exprt predicate;
      if(!rExpression(predicate, false))
        return {};
      if(lex.get_token(tk2) != ')' || lex.get_token(tk3) != ';')
        return {};
      codet statement{"contract_assert", {std::move(predicate)}};
      set_location(statement, tk1);
      return std::move(statement);
    }
  }
    if(lex.LookAhead(1)==':')        // label statement
    {
      // the label
      lex.get_token(tk1);
      // the colon
      lex.get_token(tk2);

      if(auto statement2 = rStatement())
      {
        code_labelt label(tk1.data.get(ID_C_base_name), std::move(*statement2));
        set_location(label, tk1);
        return std::move(label);
      }
      else
        return {};
    }

    return rExprStatement();

  case TOK_USING:
    {
      if(is_identifier(lex.LookAhead(1)) && lex.LookAhead(2) == '=')
      {
        cpp_declarationt declaration;
        if(!rTypedefUsing(declaration))
          return {};
        code_frontend_declt statement(
          static_cast<symbol_exprt &>(static_cast<exprt &>(declaration)));
        statement.add_source_location() = declaration.source_location();
        return std::move(statement);
      }

      cpp_usingt cpp_using;

      if(!rUsing(cpp_using))
        return {};

      // Process using declaration (including using enum)
      codet code("cpp-using");
      code.add("cpp_using", cpp_using);
      return std::move(code);
    }

    case TOK_NAMESPACE:
    {
      // namespace alias in block scope: namespace X = Y::Z;
      cpp_namespace_spect namespace_spec;
      if(!rNamespaceSpec(namespace_spec))
        return {};

      if(lex.get_token(tk1) != ';')
        return {};

      codet statement(ID_cpp_namespace_spec);
      statement.add(ID_namespace, namespace_spec);
      set_location(statement, tk1);
      return std::move(statement);
    }

  case TOK_STATIC_ASSERT:
    {
      cpp_static_assertt cpp_static_assert{nil_exprt(), nil_exprt()};

      if(!rStaticAssert(cpp_static_assert))
        return {};

      codet statement(ID_static_assert);
      statement.add_source_location()=cpp_static_assert.source_location();
      statement.operands().swap(cpp_static_assert.operands());

      return std::move(statement);
    }

    case TOK_GCC_ATTRIBUTE:
    {
      // __attribute__((...)) as a statement
      // (e.g., __attribute__((__assume__(...))))
      typet discard;
      lex.get_token();
      if(!rGCCAttribute(discard))
        return {};
      if(lex.LookAhead(0) == ';')
        lex.get_token();
      return code_skipt();
    }

  default:
    return rExprStatement();
  }
}

/*
  selection.statement: if                             [stmt.if]
  : IF '(' condition ')' statement
  | IF '(' condition ')' statement ELSE statement

  C++11 [stmt.select] (A.5)
*/
std::optional<codet> Parser::rIfStatement()
{
  cpp_tokent tk1, tk2, tk3, tk4;

  if(lex.get_token(tk1)!=TOK_IF)
    return {};

  // C++17 if constexpr
  bool is_constexpr_if = false;
  if(lex.LookAhead(0) == TOK_CONSTEXPR)
  {
    lex.get_token(tk2);
    is_constexpr_if = true;
  }

  // C++23 if consteval / if !consteval ([stmt.if]/4): the first
  // substatement is executed when the evaluation happens in an immediate
  // function context or is manifestly constant-evaluated, the else
  // substatement otherwise.  Both are kept, under the condition
  // __builtin_is_constant_evaluated() ([meta.const.eval]/1), which constant
  // evaluation folds to true and which is false at run time.
  {
    const bool negated =
      lex.LookAhead(0) == '!' && lex.LookAhead(1) == TOK_CONSTEVAL;
    if(negated || lex.LookAhead(0) == TOK_CONSTEVAL)
    {
      if(negated)
        lex.get_token(tk2); // '!'
      lex.get_token(tk2);   // consteval
      const source_locationt location = tk1.data.source_location();

      auto first = rCompoundStatement();
      if(!first.has_value())
        return {};
      std::optional<codet> second;
      if(lex.LookAhead(0) == TOK_ELSE)
      {
        lex.get_token(tk2);
        // [stmt.if]/4: "The statement, if any, in a consteval if statement
        // shall be a compound-statement."
        auto else_body = rCompoundStatement();
        if(!else_body.has_value())
          return {};
        second = std::move(*else_body);
      }

      cpp_namet callee{"__builtin_is_constant_evaluated", location};
      side_effect_expr_function_callt is_constant_evaluated(
        static_cast<exprt &>(static_cast<irept &>(callee)),
        {},
        typet{},
        location);
      exprt condition = std::move(is_constant_evaluated);
      if(negated)
      {
        // `!' as written, type-checked with its operand
        exprt negation{ID_not};
        negation.add_to_operands(std::move(condition));
        negation.add_source_location() = location;
        condition = std::move(negation);
      }

      code_ifthenelset result{std::move(condition), std::move(*first)};
      if(second.has_value())
        result.else_case() = std::move(*second);
      result.add_source_location() = location;
      return std::move(result);
    }
  }

  if(lex.get_token(tk2)!='(')
    return {};

  // C++17 if with init-statement: if(init; condition)
  exprt exp;
  codet init_stmt(ID_skip);
  bool structured_binding_condition = false;
  {
    // N5008 [stmt.pre] (C++23, P2360R0): an init-statement may also be
    // an ALIAS-DECLARATION -- `if constexpr (using T = ...; cond)`.
    // libc++ >= 22 uses this shape in __algorithm/for_each.h, so every
    // <algorithm>-including translation unit hits it.  rTypedefUsing
    // consumes the trailing ';' and registers the alias name.
    if(lex.LookAhead(0) == TOK_USING)
    {
      cpp_declarationt alias_decl;
      if(!rTypedefUsing(alias_decl))
        return {};
      init_stmt = codet(ID_decl);
      init_stmt.add_to_operands(std::move(alias_decl));
      set_location(init_stmt, tk2);
    }

    // Try: declaration with initializer ';' condition
    auto saved_pos = lex.Save();
    cpp_declarationt init_decl;
    if(
      init_stmt.get_statement() == ID_skip && rSimpleDeclaration(init_decl) &&
      lex.LookAhead(0) == ';')
    {
      lex.get_token(tk3); // consume ';'
      init_stmt = codet(ID_decl);
      init_stmt.add_to_operands(std::move(init_decl));
      set_location(init_stmt, tk2);
    }
    else
    {
      lex.Restore(saved_pos);

      // Try: declaration without initializer ';' condition
      // e.g., if(T sum; !overflow(...))
      auto saved_pos2 = lex.Save();
      typet cv_q2, integral2;
      cv_q2.make_nil();
      if(
        optCvQualify(cv_q2) && optIntegralTypeOrClassSpec(integral2) &&
        (integral2.is_not_nil() || rName(integral2)) && integral2.is_not_nil())
      {
        if(cv_q2.is_not_nil())
          merge_types(cv_q2, integral2);
        cpp_declaratort declarator2;
        if(
          rDeclarator(declarator2, kDeclarator, true, true) &&
          lex.LookAhead(0) == ';')
        {
          lex.get_token(tk3); // consume ';'
          cpp_declarationt decl2;
          decl2.type().swap(integral2);
          decl2.declarators().push_back(declarator2);
          init_stmt = codet(ID_decl);
          init_stmt.add_to_operands(std::move(decl2));
          set_location(init_stmt, tk2);
        }
        else
          lex.Restore(saved_pos2);
      }
      else
        lex.Restore(saved_pos2);
    }
    if(init_stmt.get_statement() == ID_skip)
    {
      // Try: structured binding ';' condition
      // auto [a, b] = expr ;
      // auto& [a, b] = expr ;
      bool sb_parsed = false;
      if(lex.LookAhead(0) == TOK_AUTO)
      {
        auto sb_pos = lex.Save();
        lex.get_token(tk3); // consume 'auto'

        bool is_ref = false;
        int t0 = lex.LookAhead(0);
        if(
          t0 == '[' || (t0 == '&' && lex.LookAhead(1) == '[') ||
          (t0 == TOK_ANDAND && lex.LookAhead(1) == '['))
        {
          while(lex.LookAhead(0) == '&' || lex.LookAhead(0) == TOK_ANDAND)
          {
            lex.get_token(tk3);
            is_ref = true;
          }

          if(lex.get_token(tk3) == '[')
          {
            irept bindings(ID_nil);
            bool ok = true;
            while(lex.LookAhead(0) != ']')
            {
              if(lex.LookAhead(0) == ',')
              {
                lex.get_token(tk3);
                continue;
              }
              cpp_tokent name_tk;
              if(!is_identifier(lex.get_token(name_tk)))
              {
                ok = false;
                break;
              }
              irept binding(name_tk.data.get(ID_C_base_name));
              set_location(binding, name_tk);
              bindings.get_sub().push_back(std::move(binding));
            }
            if(ok)
            {
              lex.get_token(tk3); // ]
              if(lex.LookAhead(0) == '=')
              {
                lex.get_token(tk3);
                exprt init;
                // N5008 [stmt.pre]/1, /4 (C++26): the condition itself
                // may be a structured binding declaration
                if(
                  rExpression(init, false) &&
                  (lex.LookAhead(0) == ';' || lex.LookAhead(0) == ')'))
                {
                  if(lex.LookAhead(0) == ';')
                    lex.get_token(tk3); // ;
                  else
                    structured_binding_condition = true;
                  codet sb(irep_idt("structured_binding"), {std::move(init)});
                  sb.add(irep_idt("bindings")) = std::move(bindings);
                  if(is_ref)
                    sb.set(ID_C_reference, true);
                  set_location(sb, tk3);
                  init_stmt = std::move(sb);
                  sb_parsed = true;
                }
              }
            }
          }
        }

        if(!sb_parsed)
          lex.Restore(sb_pos);
      }

      if(!sb_parsed)
      {
        // Try: expression ';' condition
        exprt init_expr;
        if(rExpression(init_expr, false) && lex.LookAhead(0) == ';')
        {
          lex.get_token(tk3); // consume ';'
          init_stmt = codet(ID_expression);
          init_stmt.add_to_operands(std::move(init_expr));
          set_location(init_stmt, tk2);
        }
        else
        {
          lex.Restore(saved_pos);
        }
      }
    }
  }

  if(structured_binding_condition)
  {
    // [stmt.pre]/4: the decision variable is the object the structured
    // binding declaration introduces, contextually converted to bool
    exp = exprt{"structured_binding_condition"};
    set_location(exp, tk2);
  }
  else if(!rCondition(exp))
    return {};

  if(lex.get_token(tk3)!=')')
    return {};

  auto then = rStatement();
  if(!then.has_value())
    return {};

  code_ifthenelset if_stmt =
    lex.LookAhead(0) == TOK_ELSE
      ? (lex.get_token(tk4),
         [&]() -> code_ifthenelset
         {
           auto otherwise = rStatement();
           if(!otherwise.has_value())
             return code_ifthenelset{
               std::move(exp), std::move(*then), codet(ID_skip)};
           return code_ifthenelset{
             std::move(exp), std::move(*then), std::move(*otherwise)};
         }())
      : code_ifthenelset{std::move(exp), std::move(*then)};
  set_location(if_stmt, tk1);

  if(is_constexpr_if)
    if_stmt.set(ID_constexpr, true);

  if(init_stmt.get_statement() != ID_skip)
  {
    code_blockt block;
    block.add(std::move(init_stmt));
    block.add(std::move(if_stmt));
    set_location(block, tk1);
    return std::move(block);
  }

  return std::move(if_stmt);
}

/*
  selection.statement: switch                         [stmt.switch]
  : SWITCH '(' condition ')' statement

  C++11 [stmt.select] (A.5)
*/
std::optional<codet> Parser::rSwitchStatement()
{
  cpp_tokent tk1, tk2, tk3;

  if(lex.get_token(tk1)!=TOK_SWITCH)
    return {};

  if(lex.get_token(tk2)!='(')
    return {};

  // C++17 switch with init-statement: switch(init; condition)
  codet init_stmt(ID_skip);
  {
    // N5008 [stmt.pre] (C++23, P2360R0): an init-statement may also be
    // an ALIAS-DECLARATION -- `if constexpr (using T = ...; cond)`.
    // libc++ >= 22 uses this shape in __algorithm/for_each.h, so every
    // <algorithm>-including translation unit hits it.  rTypedefUsing
    // consumes the trailing ';' and registers the alias name.
    if(lex.LookAhead(0) == TOK_USING)
    {
      cpp_declarationt alias_decl;
      if(!rTypedefUsing(alias_decl))
        return {};
      init_stmt = codet(ID_decl);
      init_stmt.add_to_operands(std::move(alias_decl));
      set_location(init_stmt, tk2);
    }

    auto saved_pos = lex.Save();
    cpp_declarationt init_decl;
    if(
      init_stmt.get_statement() == ID_skip && rSimpleDeclaration(init_decl) &&
      lex.LookAhead(0) == ';')
    {
      lex.get_token(tk3); // consume ';'
      init_stmt = codet(ID_decl);
      init_stmt.add_to_operands(std::move(init_decl));
      set_location(init_stmt, tk2);
    }
    else
    {
      lex.Restore(saved_pos);
      exprt init_expr;
      if(rExpression(init_expr, false) && lex.LookAhead(0) == ';')
      {
        lex.get_token(tk3); // consume ';'
        init_stmt = codet(ID_expression);
        init_stmt.add_to_operands(std::move(init_expr));
        set_location(init_stmt, tk2);
      }
      else
      {
        lex.Restore(saved_pos);
      }
    }
  }

  exprt exp;
  if(!rCondition(exp))
    return {};

  if(lex.get_token(tk3)!=')')
    return {};

  if(auto body = rStatement())
  {
    code_switcht switch_stmt(std::move(exp), std::move(*body));
    set_location(switch_stmt, tk1);

    if(init_stmt.get_statement() != ID_skip)
    {
      code_blockt block;
      block.add(std::move(init_stmt));
      block.add(std::move(switch_stmt));
      set_location(block, tk1);
      return std::move(block);
    }

    return std::move(switch_stmt);
  }
  else
    return {};
}

/*
  iteration.statement: while                          [stmt.while]
  : WHILE '(' condition ')' statement

  C++11 [stmt.iter] (A.5)
*/
std::optional<codet> Parser::rWhileStatement()
{
  cpp_tokent tk1, tk2, tk3;

  if(lex.get_token(tk1)!=TOK_WHILE)
    return {};

  if(lex.get_token(tk2)!='(')
    return {};

  exprt exp;
  if(!rCondition(exp))
    return {};

  if(lex.get_token(tk3)!=')')
    return {};

  if(auto body = rStatement())
  {
    code_whilet statement(std::move(exp), std::move(*body));
    set_location(statement, tk1);
    return std::move(statement);
  }
  else
    return {};
}

/*
  iteration.statement: do                             [stmt.do]
  : DO statement WHILE '(' expression ')' ';'

  C++11 [stmt.iter] (A.5)
*/
std::optional<codet> Parser::rDoStatement()
{
  cpp_tokent tk0, tk1, tk2, tk3, tk4;

  if(lex.get_token(tk0)!=TOK_DO)
    return {};

  auto body = rStatement();
  if(!body.has_value())
    return {};

  if(lex.get_token(tk1)!=TOK_WHILE)
    return {};

  if(lex.get_token(tk2)!='(')
    return {};

  exprt exp;
  if(!rCommaExpression(exp))
    return {};

  if(lex.get_token(tk3)!=')')
    return {};

  if(lex.get_token(tk4)!=';')
    return {};

  code_dowhilet statement(std::move(exp), std::move(*body));
  set_location(statement, tk0);
  return std::move(statement);
}

/*
  iteration.statement: for                            [stmt.for]
  : FOR '(' for.init.statement condition? ';' expression? ')' statement
  | FOR '(' for.range.declaration ':' for.range.initializer ')' statement

  for.init.statement
  : expression.statement
  | simple.declaration

  C++11 [stmt.iter] (A.5)
*/

// C++17 [stmt.ranged]/1: the for-range-declaration may be a
// structured-binding declaration `auto [a, b]`.  Parse the optional
// ref-qualifier and the identifier-list; record the names as a
// "bindings" attribute on the declaration (the typecheck-side
// for_range lowering decomposes per [dcl.struct.bind]).  Returns
// false if the lookahead is not a binding list.
bool Parser::rForRangeBindings(cpp_declarationt &declaration)
{
  const int t0 = lex.LookAhead(0);
  if(
    t0 != '[' && !(t0 == '&' && lex.LookAhead(1) == '[') &&
    !(t0 == TOK_ANDAND && lex.LookAhead(1) == '['))
  {
    return false;
  }

  cpp_tokent tk;
  bool is_ref = false;
  while(lex.LookAhead(0) == '&' || lex.LookAhead(0) == TOK_ANDAND)
  {
    lex.get_token(tk);
    is_ref = true;
  }
  if(lex.get_token(tk) != '[')
    return false;

  irept bindings(ID_nil);
  while(lex.LookAhead(0) != ']')
  {
    if(lex.LookAhead(0) == ',')
    {
      lex.get_token(tk);
      continue;
    }
    cpp_tokent name_tk;
    if(!is_identifier(lex.get_token(name_tk)))
      return false;
    irept binding(name_tk.data.get(ID_C_base_name));
    set_location(binding, name_tk);
    bindings.get_sub().push_back(std::move(binding));
  }
  lex.get_token(tk); // ]

  declaration.add(irep_idt("bindings")) = std::move(bindings);
  if(is_ref)
    declaration.set(ID_C_reference, true);
  return true;
}
std::optional<codet> Parser::rForStatement()
{
  cpp_tokent tk1, tk2, tk3, tk4;

  if(lex.get_token(tk1)!=TOK_FOR)
    return {};

  if(lex.get_token(tk2)!='(')
    return {};

  // C++11: try range-based for — for(decl : range)
  {
    cpp_token_buffert::post pos = lex.Save();

    cpp_declarationt declaration;
    if(rTypeSpecifier(declaration.type(), true))
    {
      cpp_declaratort declarator;
      if(rForRangeBindings(declaration) && lex.LookAhead(0) == ':')
      {
        lex.get_token(tk3); // consume ':'
        exprt range;
        if(rInitializeExpr(range) && lex.get_token(tk4) == ')')
        {
          if(auto body = rStatement())
          {
            codet statement("for_range");
            statement.add_to_operands(
              static_cast<exprt &>(static_cast<irept &>(declaration)));
            statement.add_to_operands(std::move(range));
            statement.add_to_operands(std::move(*body));
            set_location(statement, tk1);
            return std::move(statement);
          }
          return {};
        }
      }
      else if(
        rDeclarator(declarator, kArgDeclarator, true, false) &&
        lex.LookAhead(0) == ':')
      {
        lex.get_token(tk3); // consume ':'

        exprt range;
        if(rInitializeExpr(range) && lex.get_token(tk4) == ')')
        {
          if(auto body = rStatement())
          {
            declaration.declarators().push_back(declarator);

            codet statement("for_range");
            statement.add_to_operands(
              static_cast<exprt &>(static_cast<irept &>(declaration)));
            statement.add_to_operands(std::move(range));
            statement.add_to_operands(std::move(*body));
            set_location(statement, tk1);
            return std::move(statement);
          }
          return {};
        }
      }
    }

    lex.Restore(pos);
  }

  auto exp1 = rExprStatement();

  if(!exp1.has_value())
    return {};

  // C++20: try for(init; decl : range) after parsing init-statement
  {
    cpp_token_buffert::post pos = lex.Save();

    cpp_declarationt declaration;
    if(rTypeSpecifier(declaration.type(), true))
    {
      cpp_declaratort declarator;
      if(
        rDeclarator(declarator, kArgDeclarator, true, false) &&
        lex.LookAhead(0) == ':')
      {
        lex.get_token(tk3); // consume ':'

        exprt range;
        if(rInitializeExpr(range) && lex.get_token(tk4) == ')')
        {
          if(auto body = rStatement())
          {
            declaration.declarators().push_back(declarator);

            // Wrap init + range-for into a block
            code_blockt block;
            block.add(std::move(*exp1));

            codet range_for("for_range");
            range_for.add_to_operands(
              static_cast<exprt &>(static_cast<irept &>(declaration)));
            range_for.add_to_operands(std::move(range));
            range_for.add_to_operands(std::move(*body));
            set_location(range_for, tk1);
            block.add(std::move(range_for));
            set_location(block, tk1);
            return std::move(block);
          }
          return {};
        }
      }
    }

    lex.Restore(pos);
  }

  // N5008 [stmt.for]/1: the condition is a condition ([stmt.pre]/1), which
  // may be a declaration, as in while and if statements
  exprt exp2;

  if(lex.LookAhead(0)==';')
    exp2.make_nil();
  else if(!rCondition(exp2, ';'))
    return {};

  if(lex.get_token(tk3)!=';')
    return {};

  exprt exp3;

  if(lex.LookAhead(0)==')')
    exp3.make_nil();
  else
  {
    if(!rCommaExpression(exp3))
      return {};
  }

  if(lex.get_token(tk4)!=')')
    return {};

  if(auto body = rStatement())
  {
    code_fort statement(
      std::move(*exp1), std::move(exp2), std::move(exp3), std::move(*body));
    set_location(statement, tk1);
    return std::move(statement);
  }
  else
    return {};
}

/*
  try.block                                           [except.handle]
  : TRY compound.statement handler.seq

  handler.seq
  : handler handler.seq?

  handler
  : CATCH '(' exception.declaration ')' compound.statement

  exception.declaration
  : attribute.specifier.seq? type.specifier.seq declarator
  | attribute.specifier.seq? type.specifier.seq abstract.declarator?
  | '...'

  C++11 [except] (A.13)
*/
std::optional<codet> Parser::rTryStatement()
{
  cpp_tokent try_token;

  // The 'try' block
  if(lex.get_token(try_token) != TOK_TRY)
    return {};

  auto try_body = rCompoundStatement();
  if(!try_body.has_value())
    return {};

  code_try_catcht statement(std::move(*try_body));
  set_location(statement, try_token);

  // iterate while there are catch clauses
  do
  {
    cpp_tokent catch_token, op_token, cp_token;

    if(lex.get_token(catch_token)!=TOK_CATCH)
      return {};

    if(lex.get_token(op_token)!='(')
      return {};

    std::optional<codet> catch_op;

    if(lex.LookAhead(0)==TOK_ELLIPSIS)
    {
      cpp_tokent ellipsis_token;
      lex.get_token(ellipsis_token);
      codet ellipsis(ID_ellipsis);
      set_location(ellipsis, ellipsis_token);
      catch_op = std::move(ellipsis);
    }
    else
    {
      cpp_declarationt declaration;

      if(!rArgDeclaration(declaration))
        return {};

      // No name in the declarator? Make one.
      DATA_INVARIANT(
        declaration.declarators().size() == 1, "exactly one declarator");

      if(declaration.declarators().front().name().is_nil())
        declaration.declarators().front().name() = cpp_namet("#anon");

      code_frontend_declt code_decl(
        static_cast<symbol_exprt &>(static_cast<exprt &>(declaration)));
      set_location(code_decl, catch_token);

      catch_op = std::move(code_decl);
    }

    if(lex.get_token(cp_token)!=')')
      return {};

    if(auto body = rCompoundStatement())
    {
      code_blockt &block = to_code_block(*body);

      block.statements().insert(block.statements().begin(), *catch_op);

      statement.add_to_operands(std::move(*body));
    }
    else
      return {};
  }
  while(lex.LookAhead(0)==TOK_CATCH);

  return std::move(statement);
}

std::optional<codet> Parser::rMSC_tryStatement()
{
  // These are for 'structured exception handling',
  // and are a relic from Visual C.

  cpp_tokent tk, tk2, tk3;

  if(lex.get_token(tk)!=TOK_MSC_TRY)
    return {};

  auto body1 = rCompoundStatement();

  if(!body1.has_value())
    return {};

  if(lex.LookAhead(0)==TOK_MSC_EXCEPT)
  {
    codet statement(ID_msc_try_except);
    set_location(statement, tk);

    lex.get_token(tk);

    // get '(' comma.expression ')'

    if(lex.get_token(tk2)!='(')
      return {};

    exprt exp;
    if(!rCommaExpression(exp))
      return {};

    if(lex.get_token(tk3)!=')')
      return {};

    if(auto body2 = rCompoundStatement())
    {
      statement.add_to_operands(
        std::move(*body1), std::move(exp), std::move(*body2));
      return std::move(statement);
    }
    else
      return {};
  }
  else if(lex.LookAhead(0)==TOK_MSC_FINALLY)
  {
    codet statement(ID_msc_try_finally);
    set_location(statement, tk);

    lex.get_token(tk);

    if(auto body2 = rCompoundStatement())
    {
      statement.add_to_operands(std::move(*body1), std::move(*body2));
      return std::move(statement);
    }
    else
      return {};
  }
  else
    return {};
}

std::optional<codet> Parser::rMSC_leaveStatement()
{
  // These are for 'structured exception handling',
  // and are a relic from Visual C.

  cpp_tokent tk;

  if(lex.get_token(tk)!=TOK_MSC_LEAVE)
    return {};

  codet statement(ID_msc_leave);
  set_location(statement, tk);

  return std::move(statement);
}

std::optional<codet> Parser::rGCCAsmStatement()
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rGCCAsmStatement 1\n";
#endif // DEBUG

  // asm [volatile] ("stuff" [ : ["=S" [(__res)], ... ]]) ;

  if(lex.get_token(tk)!=TOK_GCC_ASM)
    return {};

  code_asm_gcct statement;
  set_location(statement, tk);

  if(lex.LookAhead(0)==TOK_VOLATILE)
    lex.get_token(tk);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rGCCAsmStatement 3\n";
#endif // DEBUG

  if(lex.get_token(tk)!='(')
    return {};
  if(!rString(tk))
    return {};

  statement.asm_text() = tk.data;

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rGCCAsmStatement 3\n";
#endif // DEBUG

  // An empty operand list followed by another one is written `::`
  // (`asm("" : "=r"(t) :: );` -- no inputs, empty clobbers), which the
  // lexer delivers as ONE TOK_SCOPE token.  Treat it as two ':'
  // separators: the first ends the current (empty) list, the second is
  // still pending when the loop comes round.
  bool pending_colon = false;

  while(pending_colon || lex.LookAhead(0) != ')')
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rGCCAsmStatement 4\n";
#endif // DEBUG

    // get ':'
    if(pending_colon)
      pending_colon = false;
    else
    {
      const int sep = lex.get_token(tk);
      if(sep == TOK_SCOPE)
        pending_colon = true;
      else if(sep != ':')
        return {};
    }
    if(pending_colon)
      continue;

    for(;;)
    {
      if(lex.LookAhead(0)!=TOK_STRING)
        break;

      // get String
      rString(tk);

      if(lex.LookAhead(0)=='(')
      {
        // get '('
        lex.get_token(tk);

#ifdef DEBUG
        std::cout << std::string(__indent, ' ')
                  << "Parser::rGCCAsmStatement 5\n";
#endif // DEBUG

        exprt expr;
        if(!rCommaExpression(expr))
          return {};

#ifdef DEBUG
        std::cout << std::string(__indent, ' ')
                  << "Parser::rGCCAsmStatement 6\n";
#endif // DEBUG

        if(lex.get_token(tk)!=')')
          return {};
      }

      // more?
      if(lex.LookAhead(0)!=',')
        break;
      lex.get_token(tk);
    }
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rGCCAsmStatement 7\n";
#endif // DEBUG

  if(lex.get_token(tk)!=')')
    return {};
  if(lex.get_token(tk)!=';')
    return {};

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rGCCAsmStatement 8\n";
#endif // DEBUG

  return std::move(statement);
}

std::optional<codet> Parser::rMSCAsmStatement()
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rMSCAsmStatement 1\n";
#endif // DEBUG

  // asm "STUFF"
  // asm { "STUFF" }

  if(lex.get_token(tk)!=TOK_MSC_ASM)
    return {};

  code_asmt statement;
  statement.set_flavor(ID_msc);
  set_location(statement, tk);

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rMSCAsmStatement 2\n";
#endif // DEBUG

  if(lex.LookAhead(0)=='{')
  {
    lex.get_token(tk); // eat the '{'

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rMSCAsmStatement 3\n";
#endif // DEBUG

    if(lex.LookAhead(0)!=TOK_ASM_STRING)
      return {};

    lex.get_token(tk);

    statement.add_to_operands(std::move(tk.data));
    if(lex.get_token(tk)!='}')
      return {};

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rMSCAsmStatement 4\n";
#endif // DEBUG
  }
  else
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rMSCAsmStatement 5\n";
#endif // DEBUG

    if(lex.LookAhead(0)!=TOK_ASM_STRING)
      return std::move(statement);

    lex.get_token(tk);
    statement.add_to_operands(std::move(tk.data));

#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rMSCAsmStatement 6\n";
#endif // DEBUG
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rMSCAsmStatement 7\n";
#endif // DEBUG

  return std::move(statement);
}

/*
  expression.statement                                [stmt.expr]
  : expression? ';'

  Also handles declaration.statement when the expression turns out to
  be a declaration.

  C++11 [stmt.expr] (A.5)
*/
std::optional<codet> Parser::rExprStatement()
{
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rExprStatement 0\n";
#endif

  if(lex.LookAhead(0)==';')
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rExprStatement 1\n";
#endif

    lex.get_token(tk);
    code_skipt statement;
    set_location(statement, tk);
    return std::move(statement);
  }
  else
  {
#ifdef DEBUG
    std::cout << std::string(__indent, ' ') << "Parser::rExprStatement 2\n";
#endif

    cpp_token_buffert::post pos=lex.Save();

    if(auto statement = rDeclarationStatement())
    {
#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "rDe " << statement->pretty()
                << '\n';
#endif
      return statement;
    }
    else
    {
      exprt exp;

      lex.Restore(pos);

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rExprStatement 3\n";
#endif

      if(!rCommaExpression(exp))
        return {};

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rExprStatement 4\n";
#endif

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rExprStatement 5 "
                << lex.LookAhead(0) << '\n';
#endif

      if(lex.get_token(tk)!=';')
        return {};

#ifdef DEBUG
      std::cout << std::string(__indent, ' ') << "Parser::rExprStatement 6\n";
#endif

      code_expressiont expr_statement(exp);
      expr_statement.add_source_location() = exp.source_location();
      return std::move(expr_statement);
    }
  }
}

/// Parse a condition ([stmt.pre]/1): an expression, or a declaration with an
/// initializer.  \p terminator is the token that follows the condition, `)'
/// in if, switch and while statements and `;' in a for statement.
bool Parser::rCondition(exprt &statement, int terminator)
{
  cpp_token_buffert::post pos=lex.Save();

  // C++ conditions can be a declaration!

  cpp_declarationt declaration;

  // [stmt.pre]/1, [stmt.ambig]: a condition is a declaration only if it can
  // be parsed as one completely -- `if(m && B{2} >= x)' with m a variable
  // starts like the declaration `m &&B{2}' of a reference B, but is an
  // expression (CBMC's own util/lower_byte_operators.cpp, dog-fooding)
  if(rSimpleDeclaration(declaration) && lex.LookAhead(0) == terminator)
  {
    statement=codet(ID_decl);
    statement.add_to_operands(std::move(declaration));
    return true;
  }
  else
  {
    lex.Restore(pos);

    if(!rCommaExpression(statement))
      return false;

    return true;
  }
}

/*
  declaration.statement                               [stmt.dcl]
  : block.declaration

  block.declaration                                   [dcl.pre]
  : simple.declaration
  | asm.definition
  | namespace.alias.definition
  | using.declaration
  | using.directive
  | static_assert.declaration
  | alias.declaration

  Note: if you modify this function, take a look at rDeclaration(), too.

  C++11 [stmt.dcl], [dcl.dcl] (A.5, A.6)
*/
std::optional<codet> Parser::rDeclarationStatement()
{
  cpp_storage_spect storage_spec;
  typet cv_q, integral;
  cpp_member_spect member_spec;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ')
            << "Parser::rDeclarationStatement 1\n";
#endif

  cv_q.make_nil();

  if(!optAlignas(cv_q))
    return {};

  if(!optStorageSpec(storage_spec))
    return {};

  if(!optCvQualify(cv_q))
    return {};

  // added for junk like const volatile static ...
  if(!optStorageSpec(storage_spec))
    return {};

  if(!optCvQualify(cv_q))
    return {};

  if(!optIntegralTypeOrClassSpec(integral))
    return {};

#ifdef DEBUG
  std::cout << std::string(__indent, ' ')
            << "Parser::rDeclarationStatement 2\n";
#endif

  if(integral.is_not_nil())
    return rIntegralDeclStatement(storage_spec, integral, cv_q);
  else
  {
    int t=lex.LookAhead(0);

#ifdef DEBUG
    std::cout << std::string(__indent, ' ')
              << "Parser::rDeclarationStatement 3 " << t << '\n';
#endif

    if(
      cv_q.is_not_nil() &&
      ((is_identifier(t) && lex.LookAhead(1) == '=') || t == '*'))
    {
#ifdef DEBUG
      std::cout << std::string(__indent, ' ')
                << "Parser::rDeclarationStatement 4\n";
#endif

      cpp_declarationt declaration;
      if(!rConstDeclaration(declaration))
        return {};
      return code_frontend_declt(
        static_cast<symbol_exprt &>(static_cast<exprt &>(declaration)));
    }
    else
      return rOtherDeclStatement(storage_spec, cv_q);
  }
}

/*
  integral.decl.statement
  : decl.head integral.or.class.spec {cv.qualify} {declarators} ';'
*/
std::optional<codet> Parser::rIntegralDeclStatement(
  cpp_storage_spect &storage_spec,
  typet &integral,
  typet &cv_q)
{
  cpp_tokent tk;

  if(!optCvQualify(cv_q))
    return {};

  // Handle late storage specifiers: auto constexpr x = 42;
  if(!optStorageSpec(storage_spec))
    return {};

  merge_types(cv_q, integral);

  cpp_declarationt declaration;
  declaration.type().swap(integral);
  declaration.storage_spec().swap(storage_spec);

  // `int (i) = k;', `int (*p) = &i;': see rDeclarator's [stmt.ambig] rule
  decl_specifier_is_known_type = true;
  decl_specifier_is_class_name = false;

  if(lex.LookAhead(0)==';')
  {
    lex.get_token(tk);
    code_frontend_declt statement(
      static_cast<symbol_exprt &>(static_cast<exprt &>(declaration)));
    set_location(statement, tk);
    return std::move(statement);
  }
  else
  {
    // C++17 structured bindings: auto [a, b] = expr;
    // Also auto& [a, b] = expr; and auto&& [a, b] = expr;
    int t0 = lex.LookAhead(0);
    if(
      t0 == '[' || (t0 == '&' && lex.LookAhead(1) == '[') ||
      (t0 == TOK_ANDAND && lex.LookAhead(1) == '[') ||
      (t0 == '&' && lex.LookAhead(1) == '&' && lex.LookAhead(2) == '[') ||
      (t0 == '*' && lex.LookAhead(1) == '['))
    {
      // Parse ref qualifiers
      bool is_ref = false;
      while(lex.LookAhead(0) == '&' || lex.LookAhead(0) == '*' ||
            lex.LookAhead(0) == TOK_ANDAND)
      {
        lex.get_token(tk);
        is_ref = true;
      }

      // Consume [ identifier-list ]
      if(lex.get_token(tk) != '[')
        return {};

      // Collect binding names
      irept bindings(ID_nil);
      while(lex.LookAhead(0) != ']')
      {
        if(lex.LookAhead(0) == ',')
        {
          lex.get_token(tk);
          continue;
        }
        cpp_tokent name_tk;
        if(!is_identifier(lex.get_token(name_tk)))
          return {};
        irept binding(name_tk.data.get(ID_C_base_name));
        set_location(binding, name_tk);
        bindings.get_sub().push_back(std::move(binding));
      }
      lex.get_token(tk); // ]

      // Consume = initializer ;
      exprt init = nil_exprt();
      if(lex.LookAhead(0) == '=')
      {
        lex.get_token(tk);
        if(!rExpression(init, false))
          return {};
      }
      if(lex.get_token(tk) != ';')
        return {};

      codet sb(irep_idt("structured_binding"), {std::move(init)});
      sb.add(irep_idt("bindings")) = std::move(bindings);
      if(is_ref)
        sb.set(ID_C_reference, true);
      set_location(sb, tk);
      return std::move(sb);
    }

    if(!rDeclarators(declaration.declarators(), false, true))
      return {};

    if(lex.get_token(tk)!=';')
      return {};

    code_frontend_declt statement(
      static_cast<symbol_exprt &>(static_cast<exprt &>(declaration)));
    set_location(statement, tk);
    return std::move(statement);
  }
}

/*
   other.decl.statement
   :decl.head name {cv.qualify} declarators ';'
*/
std::optional<codet>
Parser::rOtherDeclStatement(cpp_storage_spect &storage_spec, typet &cv_q)
{
  typet type_name;
  cpp_tokent tk;

#ifdef DEBUG
  indenter _i;
  std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclStatement 1\n";
#endif // DEBUG

  if(!rName(type_name))
    return {};

  // N5008 [dcl.type.simple], [over.oper.general]/1: an operator-function-id
  // or conversion-function-id does not name a type, so it cannot begin a
  // declaration statement; `operator[](to)(f);' in a member function is an
  // expression statement calling the result of `operator[](to)' (CBMC's own
  // event_grapht::copy_segment, dog-fooding).
  for(const auto &component : type_name.get_sub())
  {
    if(component.id() == ID_operator)
      return {};
  }

  // a block-scope declaration is no type-only context: `T::x *i;' in a
  // function template multiplies T::x by i ([temp.res.general], Example 6);
  // taking it for the declaration of a pointer i rejected the valid f<Bar>
  // with "found no match for symbol 'x'"
  if(names_member_of_type_template_parameter(type_name))
    return {};

  // for the `T(x);' disambiguation in rDeclarator ([stmt.ambig]): is the
  // decl-specifier a name the parser knows as a type?
  decl_specifier_is_known_type = false;
  if(type_name.id() == ID_cpp_name && type_name.get_sub().size() == 1)
  {
    const irept &n = type_name.get_sub().front();
    if(n.id() == ID_name)
    {
      const new_scopet *found = lookup_id(n.get(ID_identifier));
      // a class TEMPLATE name without template arguments is not a type
      // ([temp.names], [dcl.type.simple]): `set(o);' in a constructor body
      // calls the member function `set' declared later in the class
      // ([class.mem.general]/9.1), even with std::set in scope -- it is not a
      // declaration of o (CBMC's own object_factory_parameterst)
      decl_specifier_is_known_type =
        found != nullptr && found->is_type() &&
        found->kind != new_scopet::kindt::CLASS_TEMPLATE;
      decl_specifier_is_class_name =
        found != nullptr && found->kind == new_scopet::kindt::TAG;
    }
  }

  // C++20 constrained auto: ConceptName auto
  if(lex.LookAhead(0) == TOK_AUTO)
  {
    cpp_tokent auto_tk;
    lex.get_token(auto_tk);
    type_name = typet(ID_auto);
    set_location(type_name, auto_tk);
  }

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclStatement 2\n";
#endif // DEBUG

  if(!optCvQualify(cv_q))
    return {};

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclStatement 3\n";
#endif // DEBUG

  merge_types(cv_q, type_name);

  cpp_declarationt declaration;
  declaration.type().swap(type_name);
  declaration.storage_spec().swap(storage_spec);

  if(!rDeclarators(declaration.declarators(), false, true))
    return {};

#ifdef DEBUG
  std::cout << std::string(__indent, ' ') << "Parser::rOtherDeclStatement 4\n";
#endif // DEBUG

  if(lex.get_token(tk)!=';')
    return {};

  code_frontend_declt statement(
    static_cast<symbol_exprt &>(static_cast<exprt &>(declaration)));
  set_location(statement, tk);
  return std::move(statement);
}

/// N5008 [temp.res.general]/4-5: a qualified name whose nested-name-specifier
/// is a type template parameter, `T::x`, or a template-id with a template
/// argument that depends on a template parameter, `tbase<T>::x`, names a
/// member of an unknown specialization ([temp.dep.type]/5), which outside a
/// type-only context denotes a type only after `typename`.  Visual Studio,
/// permissive by default, defers this to the instantiation.
/// \return whether \p name is such a name, without `typename`
bool Parser::names_member_of_type_template_parameter(const irept &name)
{
  if(msvc_concepts || name.id() != ID_cpp_name || name.get_bool(ID_typename))
    return false;
  const auto &sub = name.get_sub();
  if(sub.size() < 3 || sub[0].id() != ID_name)
    return false;
  if(sub[1].id() == ID_scope_resolution)
  {
    const new_scopet *found = lookup_id(sub[0].get(ID_identifier));
    return found != nullptr &&
           found->kind == new_scopet::kindt::TYPE_TEMPLATE_PARAMETER;
  }
  // N5008 [temp.dep.type]/7, [temp.dep.type]/9: `tbase<T>::x' with a
  // template argument that depends on a template parameter names a member
  // of an unknown specialization, too -- unless tbase<T> is the current
  // instantiation ([temp.dep.type]/1), which the parser does not tell apart
  // from other specializations of an enclosing class template (or of one it
  // cannot name, a partial specialization): those are left alone
  if(
    sub.size() < 4 || sub[1].id() != ID_template_args ||
    sub[2].id() != ID_scope_resolution)
  {
    return false;
  }
  const irep_idt &template_name = sub[0].get(ID_identifier);
  const new_scopet *found = lookup_id(template_name);
  if(
    found == nullptr || (found->kind != new_scopet::kindt::CLASS_TEMPLATE &&
                         found->kind != new_scopet::kindt::TYPEDEF))
  {
    return false;
  }
  for(const new_scopet *scope = current_scope; scope != nullptr;
      scope = scope->parent)
  {
    if(
      (scope->kind == new_scopet::kindt::CLASS_TEMPLATE ||
       scope->kind == new_scopet::kindt::TAG) &&
      (scope->id == template_name ||
       id2string(scope->id).compare(0, 5, "#anon") == 0))
    {
      return false;
    }
  }
  if(
    std::find(
      definition_qualifier_names.begin(),
      definition_qualifier_names.end(),
      template_name) != definition_qualifier_names.end())
  {
    return false;
  }
  std::function<bool(const irept &)> depends = [&](const irept &node)
  {
    if(node.id() == ID_name)
    {
      const new_scopet *n = lookup_id(node.get(ID_identifier));
      if(
        n != nullptr &&
        (n->kind == new_scopet::kindt::TYPE_TEMPLATE_PARAMETER ||
         n->kind == new_scopet::kindt::NON_TYPE_TEMPLATE_PARAMETER ||
         n->kind == new_scopet::kindt::TEMPLATE_TEMPLATE_PARAMETER))
      {
        return true;
      }
    }
    for(const auto &s : node.get_sub())
    {
      if(depends(s))
        return true;
    }
    for(const auto &named : node.get_named_sub())
    {
      if(!irept::is_comment(named.first) && depends(named.second))
        return true;
    }
    return false;
  };
  return depends(sub[1]);
}

/// Whether the unqualified name a parenthesised nested declarator parsed
/// (`(x)`) is a known type or template name in the parser's scopes, in which
/// case `T(x)` is a function declaration rather than an object `x` of type T.
bool Parser::nested_declarator_names_a_type(const irept &name)
{
  if(name.id() != ID_cpp_name || name.get_sub().size() != 1)
    return true; // qualified or templated: not a plain object name
  const irept &n = name.get_sub().front();
  if(n.id() != ID_name)
    return true;
  const new_scopet *found = lookup_id(n.get(ID_identifier));
  return found != nullptr && (found->is_type() || found->is_template());
}

bool Parser::MaybeTypeNameOrClassTemplate(cpp_tokent &tk)
{
  if(!is_identifier(tk.kind))
  {
    // Expression-only keywords cannot start a type name.
    switch(tk.kind)
    {
    case TOK_SIZEOF:
    case TOK_ALIGNOF:
    case TOK_THROW:
    case TOK_NOEXCEPT:
    case TOK_TRUE:
    case TOK_FALSE:
    case TOK_NULLPTR:
    case TOK_INTEGER:
    case TOK_FLOATING:
    case TOK_CHARACTER:
    case TOK_STRING:
      return false;
    default:
      return true;
    }
  }

  irep_idt id = tk.data.get(ID_C_base_name);
  if(id.empty())
    return true;

  new_scopet *found = lookup_id(id);

  // Unknown identifier: assume it could be a type
  if(found == nullptr)
    return true;

  return found->is_type() || found->is_template();
}

void Parser::SkipTo(int token)
{
  cpp_tokent tk;

  for(;;)
  {
    int t=lex.LookAhead(0);
    if(t==token || t=='\0')
      break;
    else
      lex.get_token(tk);
  }
}

bool Parser::operator()()
{
  number_of_errors=0;
  max_errors=10;

  cpp_itemt item;

  while(rProgram(item))
  {
    parse_tree.items.push_back(item);
    item.clear();
  }

#if 0
  root_scope.print(std::cout);
#endif

  return number_of_errors!=0;
}

bool cpp_parse(cpp_parsert &cpp_parser, message_handlert &message_handler)
{
  Parser parser(cpp_parser, message_handler);
  return parser();
}
