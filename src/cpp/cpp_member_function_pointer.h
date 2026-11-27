/*******************************************************************\

Module: C++ Language Type Checking: pointers to member functions

Author: Michael Tautschnig (with Kiro)

\*******************************************************************/

/// \file
/// C++ Language Type Checking: the representation of pointers to member
/// functions
///
/// The Itanium C++ ABI (section 2.3) represents a pointer to member function
/// by two pointer-sized words: `ptr`, the address of the function (for a
/// virtual function, one plus its offset in the virtual table), and `adj`,
/// the adjustment in bytes to apply to the object address to obtain `this`.
/// Converting a pointer to member of a base class B to one of a derived class
/// D ([conv.mem]/2) adds the offset of the B subobject in D to `adj`, and
/// converting it back ([expr.static.cast]/12) subtracts it again.
///
/// While type checking, the front end keeps the type of a pointer to member
/// function a pointer type (with an `ID_to_member` annotation), but gives it
/// twice the pointer width: sizeof and the layout of classes containing such
/// pointers then match the ABI. cpp_typecheckt::
/// lower_member_function_pointers replaces these types by
/// member_function_pointer_tag(), a struct of the two words, and the
/// operations on them by operations on its members before goto conversion.
/// For a virtual function, `ptr` is the address of the thunk that dispatches
/// through the virtual table (see cpp_typecheckt::virtual_dispatch_thunk), as
/// the virtual tables of CBMC have no byte layout.
///
/// Visual Studio uses a single word for classes with single inheritance and
/// more words otherwise; in that mode the front end keeps the one-word
/// representation, which ignores `this` adjustments.

#ifndef CPROVER_CPP_CPP_MEMBER_FUNCTION_POINTER_H
#define CPROVER_CPP_CPP_MEMBER_FUNCTION_POINTER_H

#include <util/std_types.h>

/// True when pointers to member functions use the two-word representation of
/// the Itanium C++ ABI.
bool two_word_member_function_pointers();

/// True if \p type is a pointer to member function type.
bool is_member_function_pointer_type(const typet &type);

/// Give \p type, a pointer to member function type, the width of the
/// representation (see two_word_member_function_pointers); leave any other
/// type unchanged.
void set_member_function_pointer_width(typet &type);

/// The name of the struct type that lower_member_function_pointers replaces
/// pointer to member function types by.
const irep_idt &member_function_pointer_tag_identifier();

/// The struct type that lower_member_function_pointers replaces pointer to
/// member function types by: `ptr`, a pointer to code, and `adj`, a
/// ptrdiff_t.
struct_typet member_function_pointer_struct();

#endif // CPROVER_CPP_CPP_MEMBER_FUNCTION_POINTER_H
