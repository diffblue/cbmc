/*******************************************************************\

Module: The left shift of a signed integer in C and C++

Author: Kiro

\*******************************************************************/

/// \file
/// For which values of a signed left operand the configured C or C++
/// standard defines a left shift

#ifndef CPROVER_ANSI_C_SIGNED_LEFT_SHIFT_H
#define CPROVER_ANSI_C_SIGNED_LEFT_SHIFT_H

#include <util/irep.h>

/// The values of a signed E1 (of width N after the integral promotions) for
/// which a language standard defines E1 << E2, given that E2 is not negative
/// and less than N (a distance outside that range is undefined in every
/// standard: C11 6.5.7/3, N5008 [expr.shift]/1).
enum class signed_left_shiftt
{
  /// Every E1: the result is the unique value that is congruent to
  /// E1 * 2^E2 modulo 2^N (C++20 and later, N5008 [expr.shift]/2).
  ALL_VALUES,
  /// E1 is not negative and E1 * 2^E2 is representable in the unsigned type
  /// that corresponds to the result type; that value, converted to the result
  /// type, is the result (C++11 [expr.shift]/2 as amended by CWG 1457, a
  /// defect report against C++11, and C++14 and C++17). This also checks C89
  /// and C++98, which specify the value for an unsigned E1 only: a 1 may be
  /// shifted into the sign bit, not beyond it.
  NON_NEGATIVE_FITS_UNSIGNED,
  /// E1 is not negative and E1 * 2^E2 is representable in the result type
  /// (C99 to C23: C11 6.5.7/4, N3220 6.5.8/4).
  NON_NEGATIVE_FITS_SIGNED
};

/// \param mode: the language of the function that contains the shift
/// \return the rule of the configured standard of the language \p mode: of
///   the C standard (config.ansi_c.c_standard) for ID_C, of the C++ standard
///   (config.cpp.cpp_standard) for ID_cpp; for other languages
///   NON_NEGATIVE_FITS_UNSIGNED
signed_left_shiftt signed_left_shift_rule(const irep_idt &mode);

#endif // CPROVER_ANSI_C_SIGNED_LEFT_SHIFT_H
