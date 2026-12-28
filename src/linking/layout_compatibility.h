/*******************************************************************\

Module: Linking: layout compatibility of types

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Compatibility of the types that a declaration and a definition of the same
/// function or object use, e.g., when Rust code (Kani) is linked with C code,
/// and conversions between such types.

#ifndef CPROVER_LINKING_LAYOUT_COMPATIBILITY_H
#define CPROVER_LINKING_LAYOUT_COMPATIBILITY_H

class exprt;
class namespacet;
class typet;

/// How a value of one type can stand for a value of another type at a call or
/// an object that two modules declare differently. Ordered from the best to
/// the worst case.
enum class layout_compatibilityt
{
  /// The types are equal (ignoring comments such as `#c_type`).
  IDENTICAL,
  /// The types describe the same bytes in the same way. They differ only in
  /// tags, member names, zero-sized or padding members, single-member
  /// wrappers, pointee types, or integer kinds of the same width and
  /// signedness. `void` and zero-sized types are compatible in this sense.
  REPRESENTATION,
  /// The types have the same size, but there is no member-by-member
  /// correspondence (e.g., signedness differs, a pointer meets an integer, or
  /// a floating-point value meets an integer). Values are converted without
  /// changing their bits: by a typecast between integers or pointers of the
  /// same width, and by `byte_extract` otherwise.
  REINTERPRET,
  /// The sizes differ, or a size is unknown (e.g., of an incomplete struct).
  INCOMPATIBLE
};

/// Determine how a value of type \p from can stand for a value of type \p to.
/// The relation is symmetric.
layout_compatibilityt
layout_compatibility(const typet &from, const typet &to, const namespacet &ns);

/// Convert \p src to type \p type, which must not be
/// layout_compatibilityt::INCOMPATIBLE with the type of \p src. Uses member
/// accesses, struct and union constructions and typecasts where the types
/// correspond member by member, and `byte_extract` otherwise. Zero-sized
/// members of a constructed struct are zero, and padding members keep the
/// bytes of \p src. \p src is evaluated exactly once if it has side effects.
exprt layout_convert(const exprt &src, const typet &type, const namespacet &ns);

#endif // CPROVER_LINKING_LAYOUT_COMPATIBILITY_H
