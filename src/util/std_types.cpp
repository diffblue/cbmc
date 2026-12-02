/*******************************************************************\

Module: Pre-defined types

Author: Daniel Kroening, kroening@kroening.com
        Maria Svorenova, maria.svorenova@diffblue.com

\*******************************************************************/

/// \file
/// Pre-defined types

#include "std_types.h"

#include "arith_tools.h"
#include "c_types.h"
#include "namespace.h"
#include "std_expr.h"

void array_typet::check(const typet &type, const validation_modet vm)
{
  PRECONDITION(type.id() == ID_array);
  type_with_subtypet::check(type);
  const array_typet &array_type = static_cast<const array_typet &>(type);
  if(array_type.size().is_nil())
  {
    DATA_CHECK(
      vm,
      array_type.size() == nil_exprt{},
      "nil array size must be exactly nil");
  }
}

typet array_typet::index_type() const
{
  // For backwards compatibility, allow the case that the array type is
  // not annotated with an index type.
  const auto &annotated_type =
    static_cast<const typet &>(find(ID_C_index_type));
  if(annotated_type.is_nil())
    return c_index_type();
  else
    return annotated_type;
}

/// Return the sequence number of the component with given name.
std::size_t struct_union_typet::component_number(
  const irep_idt &component_name) const
{
  std::size_t number=0;

  for(const auto &c : components())
  {
    if(c.get_name() == component_name)
      return number;

    number++;
  }

  UNREACHABLE;
}

std::size_t
struct_union_typet::data_component_number(const irep_idt &component_name) const
{
  std::size_t number = 0;

  for(const auto &c : components())
  {
    if(c.get_name() == component_name)
      return number;

    if(
      c.type().id() != ID_code && !c.get_bool(ID_is_type) &&
      !c.get_bool(ID_is_static))
    {
      number++;
    }
  }

  UNREACHABLE;
}

/// Get the reference to a component with given name.
const struct_union_typet::componentt &struct_union_typet::get_component(
  const irep_idt &component_name) const
{
  for(const auto &c : components())
  {
    if(c.get_name() == component_name)
      return c;
  }

  return static_cast<const componentt &>(get_nil_irep());
}

const typet &
struct_union_typet::component_type(const irep_idt &component_name) const
{
  const auto &c = get_component(component_name);
  CHECK_RETURN(c.is_not_nil());
  return c.type();
}

struct_tag_typet &struct_typet::baset::type()
{
  return to_struct_tag_type(exprt::type());
}

const struct_tag_typet &struct_typet::baset::type() const
{
  return to_struct_tag_type(exprt::type());
}

struct_typet::baset::baset(struct_tag_typet base)
  : exprt(ID_base, std::move(base))
{
}

void struct_typet::add_base(const struct_tag_typet &base)
{
  bases().push_back(baset(base));
}

std::optional<struct_typet::baset>
struct_typet::get_base(const irep_idt &id) const
{
  for(const auto &b : bases())
  {
    // Avoid `baset::type()` here: it returns `struct_tag_typet&` and
    // contains an unconditional `to_struct_tag_type(exprt::type())`
    // whose precondition aborts when `b`'s underlying type was left
    // as something other than a struct_tag (e.g. an unresolved
    // cpp_name) by an error-recovery branch in the C++ front-end.
    // Read the type field directly via `irept::find` and gate on
    // its id, then read the identifier with `irept::get`.  This is
    // observably equivalent to the precondition-respecting path on
    // well-formed inputs.
    const typet &raw_type = static_cast<const typet &>(b.find(ID_type));
    if(raw_type.id() != ID_struct_tag)
      continue;
    if(raw_type.get(ID_identifier) == id)
      return b;
  }
  return {};
}

/// Returns true if the struct is a prefix of \a other, i.e., if this struct
/// has n components then the component types and names of this struct must
/// match the first n components of \a other struct.
/// \param other: Struct type to compare with.
bool struct_typet::is_prefix_of(const struct_typet &other) const
{
  const componentst &ot_components=other.components();
  const componentst &tt_components=components();

  if(ot_components.size()<
     tt_components.size())
    return false;

  componentst::const_iterator
    ot_it=ot_components.begin();

  for(const auto &tt_c : tt_components)
  {
    if(ot_it->type() != tt_c.type() || ot_it->get_name() != tt_c.get_name())
    {
      return false; // they just don't match
    }

    ot_it++;
  }

  return true; // ok, *this is a prefix of ot
}

/// Returns true if the type is a reference.
bool is_reference(const typet &type)
{
  return type.id()==ID_pointer &&
         type.get_bool(ID_C_reference);
}

/// Returns if the type is an R value reference.
bool is_rvalue_reference(const typet &type)
{
  return type.id()==ID_pointer &&
         type.get_bool(ID_C_rvalue_reference);
}

std::size_t bitvector_typet::width() const
{
  return get_size_t(ID_width);
}

void bitvector_typet::width(const mp_integer &width)
{
  set_width(numeric_cast_v<std::size_t>(width));
}

/// Identify whether a given type is constant itself or contains constant
/// components.
/// Examples include:
///  - const int a;
///  - struct contains_constant_pointer {  int x; int * const p; };
///  - const int b[3];
/// \param type: The type we want to query constness of.
/// \param ns: The namespace, needed for resolution of symbols.
/// \return Whether passed in type is const or not.
bool is_constant_or_has_constant_components(
  const typet &type,
  const namespacet &ns)
{
  // Helper function to avoid the code duplication in the branches
  // below.
  const auto has_constant_components = [&ns](const typet &subtype) -> bool {
    if(subtype.id() == ID_struct || subtype.id() == ID_union)
    {
      const auto &struct_union_type = to_struct_union_type(subtype);
      for(const auto &component : struct_union_type.components())
      {
        if(is_constant_or_has_constant_components(component.type(), ns))
          return true;
      }
    }
    return false;
  };

  // There are 4 possibilities the code below is handling.
  // The possibilities are enumerated as comments, to show
  // what each code is supposed to be handling. For more
  // comprehensive test case for this, take a look at
  // regression/cbmc/no_nondet_static/main.c

  // const int a;
  if(type.get_bool(ID_C_constant))
    return true;

  // This is a termination condition to break the recursion
  // for recursive types such as the following:
  // struct list { const int datum; struct list * next; };
  // NOTE: the difference between this condition and the previous
  // one is that this one always returns.
  if(type.id() == ID_pointer)
    return type.get_bool(ID_C_constant);

  // When we have a case like the following, we don't immediately
  // see the struct t. Instead, we only get to see symbol t1, which
  // we have to use the namespace to resolve to its definition:
  // struct t { const int a; };
  // struct t t1;
  if(type.id() == ID_struct_tag)
  {
    const auto &resolved_type = ns.follow_tag(to_struct_tag_type(type));
    return has_constant_components(resolved_type);
  }
  else if(type.id() == ID_union_tag)
  {
    const auto &resolved_type = ns.follow_tag(to_union_tag_type(type));
    return has_constant_components(resolved_type);
  }

  // In a case like this, where we see an array (b[3] here), we know that
  // the array contains subtypes. We get the first one, and
  // then resolve it to its  definition through the usage of the namespace.
  // struct contains_constant_pointer { int x; int * const p; };
  // struct contains_constant_pointer b[3] = { {23, &y}, {23, &y}, {23, &y} };
  if(type.has_subtype())
  {
    const auto &subtype = to_type_with_subtype(type).subtype();
    return is_constant_or_has_constant_components(subtype, ns);
  }

  return false;
}

vector_typet::vector_typet(
  typet _index_type,
  typet _element_type,
  constant_exprt _size)
  : type_with_subtypet(ID_vector, std::move(_element_type))
{
  index_type_nonconst() = std::move(_index_type);
  size() = std::move(_size);
}

typet vector_typet::index_type() const
{
  // For backwards compatibility, allow the case that the array type is
  // not annotated with an index type.
  const auto &annotated_type =
    static_cast<const typet &>(find(ID_C_index_type));
  if(annotated_type.is_nil())
    return c_index_type();
  else
    return annotated_type;
}

const constant_exprt &vector_typet::size() const
{
  return static_cast<const constant_exprt &>(find(ID_size));
}

constant_exprt &vector_typet::size()
{
  return static_cast<constant_exprt &>(add(ID_size));
}

/// True if \p t1 and \p t2 are structs (or tags of structs) whose data
/// members, in declaration order, have the same types or are themselves such
/// structs: the layout-compatible classes of C++ [class.mem.general]/27.  A
/// value of one such type has the object representation of a value of the
/// other.  The C and the C++ front ends name the members of the same struct
/// differently (C++ qualifies them with the class, and the two name an
/// anonymous member differently), so the types of a struct that C and C++
/// code exchange by value differ: such a value is converted by
/// reinterpreting its bytes, not member by member (whose names do not
/// match).
bool layout_compatible_structs(
  const typet &t1,
  const typet &t2,
  const namespacet &ns)
{
  if(
    (t1.id() != ID_struct && t1.id() != ID_struct_tag) ||
    (t2.id() != ID_struct && t2.id() != ID_struct_tag))
  {
    return false;
  }
  const struct_typet &s1 = t1.id() == ID_struct_tag
                             ? ns.follow_tag(to_struct_tag_type(t1))
                             : to_struct_type(t1);
  const struct_typet &s2 = t2.id() == ID_struct_tag
                             ? ns.follow_tag(to_struct_tag_type(t2))
                             : to_struct_type(t2);
  if(
    s1.is_incomplete() || s2.is_incomplete() ||
    s1.components().size() != s2.components().size())
  {
    return false;
  }
  for(std::size_t i = 0; i < s1.components().size(); ++i)
  {
    const typet &c1 = s1.components()[i].type();
    const typet &c2 = s2.components()[i].type();
    if(c1 != c2 && !layout_compatible_structs(c1, c2, ns))
      return false;
  }
  return true;
}
