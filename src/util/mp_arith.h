/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_UTIL_MP_ARITH_H
#define CPROVER_UTIL_MP_ARITH_H

#include "invariant.h"

#include <iosfwd>
#include <string>

#include "big-int/bigint.hh"

// NOLINTNEXTLINE(readability/identifiers)
typedef BigInt mp_integer;

std::ostream &operator<<(std::ostream &, const mp_integer &);
mp_integer operator>>(const mp_integer &, const mp_integer &);
mp_integer operator<<(const mp_integer &, const mp_integer &);
mp_integer bitwise_or(const mp_integer &, const mp_integer &);
mp_integer bitwise_and(const mp_integer &, const mp_integer &);
mp_integer bitwise_xor(const mp_integer &, const mp_integer &);

// Shifts and rotations of bit patterns of any width. Each function reads its
// operand `a` as the `true_size` least significant bits of the two's
// complement representation of `a` (that is, modulo 2^true_size), so `a` may
// be given as an unsigned or as a two's complement number and may lie outside
// the range of either. arith_right_shift and logic_left_shift return the
// resulting pattern as a two's complement number, the other four as an
// unsigned number, whatever the sign of `a`. The distance `b` must not be
// negative and may exceed `true_size`. `true_size` may be 0: the only 0-bit
// pattern is 0, which all six functions return then.

/// Left shift of a bit pattern, with the result as an unsigned number.
///
/// Computes the same bits as logic_left_shift, which returns them as a two's
/// complement number instead.
/// \param a: the operand, read as a \p true_size-bit pattern
/// \param b: the distance, must not be negative
/// \param true_size: the width of the pattern; if it is 0, the result is 0
/// \return the shifted pattern as an unsigned number, in [0, 2^true_size);
///   0 if \p b is at least \p true_size
mp_integer arith_left_shift(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size);

/// Arithmetic right shift of a bit pattern, with the result as a two's
/// complement number.
///
/// The vacated bits are copies of the top bit (bit true_size-1) of the
/// pattern.
/// \param a: the operand, read as a \p true_size-bit pattern
/// \param b: the distance, must not be negative
/// \param true_size: the width of the pattern; if it is 0, the result is 0
/// \return the shifted pattern as a two's complement number, in
///   [-2^(true_size-1), 2^(true_size-1)); if \p b is at least \p true_size,
///   -1 if the top bit of the pattern is set and 0 otherwise
mp_integer arith_right_shift(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size);

/// Left shift of a bit pattern, with the result as a two's complement number.
///
/// Computes the same bits as arith_left_shift, which returns them as an
/// unsigned number instead.
/// \param a: the operand, read as a \p true_size-bit pattern
/// \param b: the distance, must not be negative
/// \param true_size: the width of the pattern; if it is 0, the result is 0
/// \return the shifted pattern as a two's complement number, in
///   [-2^(true_size-1), 2^(true_size-1)); 0 if \p b is at least \p true_size
mp_integer logic_left_shift(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size);

/// Logical right shift of a bit pattern, with the result as an unsigned
/// number.
///
/// The vacated bits are zero.
/// \param a: the operand, read as a \p true_size-bit pattern
/// \param b: the distance, must not be negative
/// \param true_size: the width of the pattern; if it is 0, the result is 0
/// \return the shifted pattern as an unsigned number, in [0, 2^true_size);
///   0 if \p b is at least \p true_size
mp_integer logic_right_shift(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size);

/// Rotation of a bit pattern to the right, with the result as an unsigned
/// number.
///
/// Bit i of the result is bit (i + b) mod true_size of the pattern.
/// \param a: the operand, read as a \p true_size-bit pattern
/// \param b: the distance, must not be negative; it is taken modulo
///   \p true_size
/// \param true_size: the width of the pattern; if it is 0, the result is 0
/// \return the rotated pattern as an unsigned number, in [0, 2^true_size)
mp_integer
rotate_right(const mp_integer &a, const mp_integer &b, std::size_t true_size);

/// Rotation of a bit pattern to the left, with the result as an unsigned
/// number.
///
/// Bit (i + b) mod true_size of the result is bit i of the pattern.
/// \param a: the operand, read as a \p true_size-bit pattern
/// \param b: the distance, must not be negative; it is taken modulo
///   \p true_size
/// \param true_size: the width of the pattern; if it is 0, the result is 0
/// \return the rotated pattern as an unsigned number, in [0, 2^true_size)
mp_integer
rotate_left(const mp_integer &a, const mp_integer &b, std::size_t true_size);

const std::string integer2string(const mp_integer &, unsigned base=10);
const mp_integer string2integer(const std::string &, unsigned base=10);
const std::string integer2binary(const mp_integer &, std::size_t width);
const mp_integer binary2integer(const std::string &, bool is_signed);

// https://www.fluentcpp.com/2016/12/08/strong-types-for-strong-interfaces/
template <typename Tag>
class named_mp_integert
{
public:
  explicit named_mp_integert(const mp_integer &generic) : value(generic)
  {
  }

  explicit named_mp_integert(mp_integer &&generic) : value(std::move(generic))
  {
  }

  const mp_integer &get() const
  {
    return value;
  }

  named_mp_integert &operator+=(const named_mp_integert &other)
  {
    value += other.value;
    return *this;
  }

  named_mp_integert &operator-=(const named_mp_integert &other)
  {
    value -= other.value;
    return *this;
  }

  named_mp_integert &operator%=(const named_mp_integert &other)
  {
    value %= other.value;
    return *this;
  }

  bool operator<(const named_mp_integert &other) const
  {
    return value < other.value;
  }

  bool operator>(const named_mp_integert &other) const
  {
    return value > other.value;
  }

  bool operator<=(const named_mp_integert &other) const
  {
    return value <= other.value;
  }

  bool operator>=(const named_mp_integert &other) const
  {
    return value >= other.value;
  }

  bool operator==(const named_mp_integert &other) const
  {
    return value == other.value;
  }

  bool operator!=(const named_mp_integert &other) const
  {
    return value != other.value;
  }

private:
  mp_integer value;
};

template <typename T>
inline named_mp_integert<T>
operator+(const named_mp_integert<T> &lhs, const named_mp_integert<T> &rhs)
{
  return named_mp_integert<T>{lhs} += rhs;
}

template <typename T>
inline named_mp_integert<T>
operator-(const named_mp_integert<T> &lhs, const named_mp_integert<T> &rhs)
{
  return named_mp_integert<T>{lhs} -= rhs;
}

template <typename T>
inline named_mp_integert<T>
operator*(const named_mp_integert<T> &lhs, const mp_integer &rhs)
{
  return named_mp_integert<T>{lhs.get() * rhs};
}

template <typename T>
inline named_mp_integert<T>
operator*(const mp_integer &lhs, const named_mp_integert<T> &rhs)
{
  return named_mp_integert<T>{lhs * rhs.get()};
}

template <typename T>
inline named_mp_integert<T>
operator%(const named_mp_integert<T> &lhs, const named_mp_integert<T> &rhs)
{
  PRECONDITION(rhs.get() > 0);
  return named_mp_integert<T>{lhs} %= rhs;
}

template <typename T>
inline mp_integer
operator/(const named_mp_integert<T> &lhs, const named_mp_integert<T> &rhs)
{
  // division yields just a number
  PRECONDITION(rhs.get() > 0);
  return lhs.get() / rhs.get();
}

template <typename T>
inline std::ostream &
operator<<(std::ostream &os, const named_mp_integert<T> &value)
{
  os << value.get();
  return os;
}

struct bits_tagt
{
};
using bitst = named_mp_integert<bits_tagt>;

struct bytes_tagt
{
};
using bytest = named_mp_integert<bytes_tagt>;

/// Convert \p bytes to bits assuming \p bits_per_byte number of bits in one
/// byte.
inline bitst bytes_to_bits(const bytest &bytes, const mp_integer &bits_per_byte)
{
  return bitst{bytes.get() * bits_per_byte};
}

/// Convert \p bits to bytes assuming \p bits_per_byte number of bits in one
/// byte, rounding downwards.
inline bytest
bits_to_bytes_trunc(const bitst &bits, const mp_integer &bits_per_byte)
{
  PRECONDITION(bits_per_byte > 0);
  return bytest{bits.get() / bits_per_byte};
}

/// Convert \p bits to bytes assuming \p bits_per_byte number of bits in one
/// byte, rounding upwards.
inline bytest
bits_to_bytes_ceil(const bitst &bits, const mp_integer &bits_per_byte)
{
  PRECONDITION(bits_per_byte > 0);
  return bytest{(bits.get() + bits_per_byte - 1) / bits_per_byte};
}

#endif // CPROVER_UTIL_MP_ARITH_H
