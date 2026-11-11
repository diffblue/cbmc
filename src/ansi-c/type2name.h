/*******************************************************************\

Module: Type Naming for C

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/

/// \file
/// Type Naming for C

#ifndef CPROVER_ANSI_C_TYPE2NAME_H
#define CPROVER_ANSI_C_TYPE2NAME_H

#include <string>

class namespacet;
class typet;

std::string type2name(const typet &type, const namespacet &ns);

/// Like type2name, but describes named struct and union tags that \p type
/// refers to by their name only, not by their body. This is used to name
/// anonymous structs and unions: their names must not depend on whether a
/// named tag that they refer to is complete, as the type is the same in
/// translation units where it is complete and in those where it is not.
/// anonymous_tag_name turns the result into the identifier of the tag.
std::string anonymous_type2name(const typet &type, const namespacet &ns);

/**
 * Constructs a string describing the given type, which can be used as part of
 * a `C` identifier. The resulting identifier is not guaranteed to uniquely
 * identify the type in all cases.
 * @param type Internal representation of the type to describe.
 * @param ns Namespace for looking up any types on which the `type` parameter
 *   depends.
 * @return An identifying string which can be used as part of a `C` identifier.
 */
std::string type_to_partial_identifier(const typet &type, const namespacet &ns);

#endif // CPROVER_ANSI_C_TYPE2NAME_H
