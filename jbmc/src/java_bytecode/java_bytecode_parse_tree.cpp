/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "java_bytecode_parse_tree.h"

#include <util/arith_tools.h>
#include <util/namespace.h>
#include <util/symbol_table.h>

#include "expr2java.h"
#include "java_utils.h"

#include <algorithm>
#include <ostream>

namespace
{
/// expr2java for the types and values in a parse tree. These refer to classes
/// by struct tags, but there are no symbols for classes while they are being
/// parsed, and expr2java looks up a struct tag to write its tag name. This
/// writes a reference to a class, and the struct tag of a class, as the name
/// of the class, and a Java array as its element type followed by `[]`,
/// without any lookup. It writes the unsigned numbers in operands of
/// instructions as numbers. It also writes the operands of field
/// instructions, newarray and invokedynamic, which expr2java would write as
/// irep dumps.
class parse_tree_expr2javat : public expr2javat
{
public:
  explicit parse_tree_expr2javat(const namespacet &ns) : expr2javat{ns}
  {
  }

protected:
  std::string convert_rec(
    const typet &src,
    const c_qualifierst &qualifiers,
    const std::string &declarator) override;

  std::string
  convert_constant(const constant_exprt &src, unsigned &precedence) override;

  std::string
  convert_with_precedence(const exprt &src, unsigned &precedence) override;
};
} // namespace

std::string parse_tree_expr2javat::convert_rec(
  const typet &src,
  const c_qualifierst &qualifiers,
  const std::string &declarator)
{
  // A reference type is a pointer to the struct tag of a class.
  if(
    src.id() == ID_pointer &&
    to_pointer_type(src).base_type().id() == ID_struct_tag)
  {
    return convert_rec(
      to_pointer_type(src).base_type(), qualifiers, declarator);
  }

  // The types in a parse tree have no qualifiers.
  const std::string d = declarator.empty() ? declarator : " " + declarator;

  if(src.id() == ID_struct_tag)
  {
    const struct_tag_typet &tag = to_struct_tag_type(src);
    if(is_java_array_tag(tag.get_identifier()))
      return convert(java_array_element_type(tag)) + "[]" + d;

    return id2string(strip_java_namespace_prefix(tag.get_identifier())) + d;
  }

  // The operand of newarray is the element type: a type whose id is the name
  // of a primitive type, or ID_bool for boolean.
  if(src.id() == ID_bool)
    return "boolean" + d;
  if(
    src.id() == ID_char || src.id() == ID_float || src.id() == ID_double ||
    src.id() == ID_byte || src.id() == ID_short || src.id() == ID_int ||
    src.id() == ID_long)
  {
    return id2string(src.id()) + d;
  }

  return expr2javat::convert_rec(src, qualifiers, declarator);
}

std::string parse_tree_expr2javat::convert_constant(
  const constant_exprt &src,
  unsigned &precedence)
{
  // The parser gives branch targets, indices of local variables, and the
  // counts and dimensions in some instructions unsigned bit-vector types.
  // expr2java writes constants of type unsignedbv_typet{16}, which is
  // java_char_type(), and of type unsignedbv_typet{8}, which is char_type()
  // where char is unsigned, as character literals. There are no constants of
  // type char in a parse tree: the constant pool stores them as int.
  if(src.type().id() == ID_unsignedbv)
    return integer2string(numeric_cast_v<mp_integer>(src));

  return expr2javat::convert_constant(src, precedence);
}

std::string parse_tree_expr2javat::convert_with_precedence(
  const exprt &src,
  unsigned &precedence)
{
  // The operand of getfield, putfield, getstatic and putstatic
  if(const auto fieldref = expr_try_dynamic_cast<fieldref_exprt>(src))
  {
    precedence = 16;
    return id2string(strip_java_namespace_prefix(fieldref->class_name())) +
           '.' + id2string(fieldref->component_name()) + " : " +
           convert(fieldref->type());
  }

  // The first operand of invokedynamic, which has the method type of the call
  // site
  if(src.id() == "invokedynamic")
  {
    precedence = 16;
    return convert(src.type());
  }

  return expr2javat::convert_with_precedence(src, precedence);
}

/// Write an expression of a parse tree, see \ref parse_tree_expr2javat.
static std::string parse_tree_expr2java(const exprt &expr)
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  parse_tree_expr2javat expr2java{ns};
  expr2java.get_shorthands(expr);
  return expr2java.convert(expr);
}

/// Write a type of a parse tree, see \ref parse_tree_expr2javat.
static std::string parse_tree_type2java(const typet &type)
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  parse_tree_expr2javat expr2java{ns};
  return expr2java.convert(type);
}

void java_bytecode_parse_treet::output(std::ostream &out) const
{
  parsed_class.output(out);

  out << "Class references:\n";
  for(const auto &class_ref : class_refs)
    out << "  " << class_ref << '\n';
}

void java_bytecode_parse_treet::classt::output(std::ostream &out) const
{
  for(const auto &annotation : annotations)
  {
    annotation.output(out);
    out << '\n';
  }

  out << "class " << name;
  if(!super_class.empty())
    out << " extends " << super_class;
  out << " {" << '\n';

  for(const auto &field : fields)
    field.output(out);

  out << '\n';

  for(const auto &method : methods)
    method.output(out);

  out << '}' << '\n';
  out << '\n';
}

void java_bytecode_parse_treet::annotationt::output(std::ostream &out) const
{
  out << '@' << parse_tree_type2java(type);

  if(!element_value_pairs.empty())
  {
    out << '(';

    bool first=true;
    for(const auto &element_value_pair : element_value_pairs)
    {
      if(first)
        first=false;
      else
        out << ", ";
      element_value_pair.output(out);
    }

    out << ')';
  }
}

void java_bytecode_parse_treet::annotationt::element_value_pairt::output(
  std::ostream &out) const
{
  out << '"' << element_name << '"' << '=';
  out << parse_tree_expr2java(value);
}

/// Find an annotation given its name
/// \param annotations: A vector of annotationt
/// \param annotation_type_name: An irep_idt representing the name of the
///   annotation class, e.g. java::java.lang.SuppressWarnings
/// \return The first annotation with the given name in annotations if one
///   exists, an empty std::optional otherwise.
std::optional<java_bytecode_parse_treet::annotationt>
java_bytecode_parse_treet::find_annotation(
  const annotationst &annotations,
  const irep_idt &annotation_type_name)
{
  const auto annotation_it = std::find_if(
    annotations.begin(),
    annotations.end(),
    [&annotation_type_name](const annotationt &annotation) {
      if(annotation.type.id() != ID_pointer)
        return false;
      const typet &type = to_pointer_type(annotation.type).base_type();
      return type.id() == ID_struct_tag &&
             to_struct_tag_type(type).get_identifier() == annotation_type_name;
    });
  if(annotation_it == annotations.end())
    return {};
  return *annotation_it;
}

void java_bytecode_parse_treet::methodt::output(std::ostream &out) const
{
  for(const auto &annotation : annotations)
  {
    out << "  ";
    annotation.output(out);
    out << '\n';
  }

  out << "  ";

  if(is_public)
    out << "public ";

  if(is_protected)
    out << "protected ";

  if(is_private)
    out << "private ";

  if(is_static)
    out << "static ";

  if(is_final)
    out << "final ";

  if(is_native)
    out << "native ";

  if(is_synchronized)
    out << "synchronized ";

  out << name;
  out << " : " << descriptor;

  out << '\n';

  out << "  {" << '\n';

  for(const auto &i : instructions)
  {
    if(!i.source_location.get_line().empty())
      out << "    // " << i.source_location << '\n';

    out << "    " << i.address << ": ";
    out << bytecode_info[i.bytecode].mnemonic;

    bool first = true;
    for(const auto &arg : i.args)
    {
      if(first)
        first = false;
      else
        out << ',';
      out << ' ' << parse_tree_expr2java(arg);
    }

    out << '\n';
  }

  out << "  }" << '\n';

  out << '\n';

  out << "  Locals:\n";
  for(const auto &v : local_variable_table)
  {
    out << "    " << v.index << ": " << v.name << ' '
        << v.descriptor << '\n';
  }

  out << '\n';
}

void java_bytecode_parse_treet::fieldt::output(std::ostream &out) const
{
  for(const auto &annotation : annotations)
  {
    out << "  ";
    annotation.output(out);
    out << '\n';
  }

  out << "  ";

  if(is_public)
    out << "public ";

  if(is_static)
    out << "static ";

  out << name;
  out << " : " << descriptor << ';';

  out << '\n';
}
