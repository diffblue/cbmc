/*******************************************************************\

Module: Checks for Errors in C/C++ Programs

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Checks for Errors in C/C++ Programs

#ifndef CPROVER_CPROVER_C_SAFETY_CHECKS_H
#define CPROVER_CPROVER_C_SAFETY_CHECKS_H

class goto_modelt;

/// Selects the checks added by c_safety_checks. The defaults are the
/// standard checks, i.e., the checks that cbmc performs unless
/// --no-standard-checks is given.
struct c_safety_checks_optionst
{
  /// Assert that array indices are within bounds
  bool bounds_check = true;

  /// Assert that dereferenced pointers point to a live object, and that
  /// the access is within the bounds of that object
  bool pointer_check = true;

  /// Assert that divisors are not zero
  bool div_by_zero_check = true;

  /// Assert that signed +, -, *, /, <<, and unary minus do not overflow
  bool signed_overflow_check = true;

  /// Assert that shift distances are not negative and less than the width
  /// of the shifted operand, and that signed left shifts are not applied
  /// to negative values
  bool undefined_shift_check = true;

  /// Check that pointers are not NULL, point to live objects, and are within
  /// the bounds of the object in three separate assertions, instead of a
  /// single one, to report why an access fails.
  bool pointer_check_details = false;
};

void c_safety_checks(goto_modelt &, const c_safety_checks_optionst &);
void no_assertions(goto_modelt &);

#endif // CPROVER_CPROVER_C_SAFETY_CHECKS_H
