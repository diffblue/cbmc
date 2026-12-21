/*******************************************************************\

Module: The left shift of a signed integer in C and C++

Author: Kiro

\*******************************************************************/

/// \file
/// For which values of a signed left operand the configured C or C++
/// standard defines a left shift

#include "signed_left_shift.h"

#include <util/config.h>

signed_left_shiftt signed_left_shift_rule(const irep_idt &mode)
{
  if(mode == ID_C)
  {
    // C89 3.3.7 (as C++98 [expr.shift]/2) specifies the value of E1 << E2
    // for an unsigned E1 only; 1 << 31 is accepted. C99 to C23 (C11 6.5.7/4,
    // N3220 6.5.8/4): E1 non-negative and E1 * 2^E2 representable in the
    // result type, otherwise undefined.
    if(config.ansi_c.c_standard == configt::ansi_ct::c_standardt::C89)
      return signed_left_shiftt::NON_NEGATIVE_FITS_UNSIGNED;
    else
      return signed_left_shiftt::NON_NEGATIVE_FITS_SIGNED;
  }
  else if(mode == ID_cpp)
  {
    // C++20 and later (N5008 [expr.shift]/2, P1236R1): the unique value
    // congruent to E1 * 2^E2 modulo 2^N, for every E1.
    // C++11 [expr.shift]/2 as amended by CWG 1457 (a defect report against
    // C++11, which GCC and Clang apply to C++11 too; the wording of C++14
    // and C++17): E1 non-negative and E1 * 2^E2 representable in the
    // corresponding unsigned type, otherwise undefined.
    // C++98 [expr.shift]/2 has C89's wording, and is checked as C89 is.
    if(config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP20)
      return signed_left_shiftt::ALL_VALUES;
    else
      return signed_left_shiftt::NON_NEGATIVE_FITS_UNSIGNED;
  }
  else
  {
    // no rule of their own is modelled for other languages
    return signed_left_shiftt::NON_NEGATIVE_FITS_UNSIGNED;
  }
}
