/*******************************************************************\

Module: Narrowing conversion functions

Author: Diffblue Ltd.

\*******************************************************************/

#ifndef CPROVER_UTIL_NARROW_H
#define CPROVER_UTIL_NARROW_H

#include "invariant.h"

#include <stdexcept>
#include <type_traits>

/// Alias for static_cast intended to be used for numeric casting
/// Rationale: Easier to grep than static_cast
template <typename output_type, typename input_type>
output_type narrow_cast(input_type value)
{
  static_assert(
    std::is_arithmetic<input_type>::value &&
      std::is_arithmetic<output_type>::value,
    "narrow_cast is intended only for numeric conversions");
  return static_cast<output_type>(value);
}

/// \return True if and only if converting \p input to output_type does
///   not preserve its value
template <typename output_type, typename input_type>
bool narrowing_changes_value(input_type input)
{
  // Converting a floating-point value that is out of range is undefined
  // behaviour, which no check after the conversion can detect.
  static_assert(
    std::is_integral<input_type>::value && std::is_integral<output_type>::value,
    "only integral conversions are checked");
  const auto output = static_cast<output_type>(input);
  if(static_cast<input_type>(output) != input)
    return true;
  // The round trip alone misses a sign change whenever exactly one type is
  // signed and the unsigned type is at least as wide as the signed one
  // (unsigned(-1) and unsigned long long(-1) both convert back to -1).
  if constexpr(
    std::is_signed<input_type>::value != std::is_signed<output_type>::value)
  {
    return (input < input_type{}) != (output < output_type{});
  }
  return false;
}

/// Run-time checked narrowing cast. Raises an invariant if the input
/// value cannot be converted to the output value without data loss
///
/// Template accepts a single argument - the return type. Input type
/// is deduced from the function argument and shouldn't be specified
template <typename output_type, typename input_type>
output_type narrow(input_type input)
{
  const auto output = static_cast<output_type>(input);
  INVARIANT(static_cast<input_type>(output) == input, "Data loss detected");
  return output;
}

/// Run-time checked narrow cast. Throws a std::out_of_range error
/// if the input cannot be converted to the output_type without data loss
template <typename output_type, typename input_type>
output_type narrow_or_throw_out_of_range(input_type input)
{
  if(narrowing_changes_value<output_type>(input))
  {
    throw std::out_of_range{"narrowing gave a different value than expected"};
  }
  return static_cast<output_type>(input);
}

#endif // CPROVER_UTIL_NARROW_H
