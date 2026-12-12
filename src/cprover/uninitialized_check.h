/*******************************************************************\

Module: Check for Uses of Uninitialized Local Variables

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Check for Uses of Uninitialized Local Variables

#ifndef CPROVER_CPROVER_UNINITIALIZED_CHECK_H
#define CPROVER_CPROVER_UNINITIALIZED_CHECK_H

class goto_modelt;

/// Instruments the program with assertions that no local variable is read
/// before it has been written.  Each local variable is given shadow
/// variables of Boolean type, which record whether the variable has been
/// initialized.  Struct members are tracked individually, as are the elements
/// of small arrays of scalars; other arrays and unions are tracked as a
/// whole, i.e., a write to any part initializes all of them.
///
/// Writes through pointers are not tracked.  Instead, a variable whose
/// address is taken is considered to be initialized from that point on.
/// Hence, the check may miss uses of uninitialized variables, but does not
/// report variables that are initialized through pointers.
void uninitialized_check(goto_modelt &);

#endif // CPROVER_CPROVER_UNINITIALIZED_CHECK_H
