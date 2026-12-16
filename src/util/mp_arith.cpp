/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "mp_arith.h"

#include <algorithm>
#include <cctype>
#include <climits>
#include <vector>

#include "arith_tools.h"
#include "invariant.h"

mp_integer operator>>(const mp_integer &a, const mp_integer &b)
{
  mp_integer power=::power(2, b);

  if(a>=0)
    return a/power;
  else
  {
    // arithmetic shift right isn't division for negative numbers!
    // http://en.wikipedia.org/wiki/Arithmetic_shift

    if((a%power)==0)
      return a/power;
    else
      return a/power-1;
  }
}

mp_integer operator<<(const mp_integer &a, const mp_integer &b)
{
  return a*power(2, b);
}

std::ostream &operator<<(std::ostream &out, const mp_integer &n)
{
  out << integer2string(n);
  return out;
}

/// \par parameters: string of '0'-'9' etc. most significant digit first
/// base of number representation
/// \return mp_integer
const mp_integer string2integer(const std::string &n, unsigned base)
{
  for(std::size_t i=0; i<n.size(); i++)
    if(!(isalnum(n[i]) || (n[i]=='-' && i==0)))
      return 0;

  return mp_integer(n.c_str(), base);
}

/// \return string of '0'/'1', most significant bit first
const std::string integer2binary(const mp_integer &n, std::size_t width)
{
  mp_integer a(n);

  if(width==0)
    return "";

  bool neg=a.is_negative();

  if(neg)
  {
    a.negate();
    a=a-1;
  }

  std::size_t len = a.digits(2) + 2;
  std::vector<char> buffer(len);
  char *s = a.as_string(buffer.data(), len, 2);

  std::string result(s);

  if(result.size()<width)
  {
    std::string fill;
    fill.resize(width-result.size(), '0');
    result=fill+result;
  }
  else if(result.size()>width)
    result=result.substr(result.size()-width, width);

  if(neg)
  {
    for(std::size_t i=0; i<result.size(); i++)
      result[i]=(result[i]=='0')?'1':'0';
  }

  return result;
}

const std::string integer2string(const mp_integer &n, unsigned base)
{
  unsigned len = n.digits(base) + 2;
  std::vector<char> buffer(len);
  char *s = n.as_string(buffer.data(), len, base);

  std::string result(s);

  return result;
}

/// convert binary string representation to mp_integer
/// \par parameters: string of '0'/'1', most significant bit first
/// \return mp_integer
const mp_integer binary2integer(const std::string &n, bool is_signed)
{
  if(n.empty())
    return 0;

  if(n.size() <= (sizeof(unsigned long) * CHAR_BIT))
  {
    // this is a tuned implementation for short integers

    unsigned long mask=1;
    mask=mask << (n.size()-1);
    mp_integer top_bit=(n[0]=='1') ? mask : 0;
    if(is_signed)
      top_bit.negate();
    mask>>=1;
    unsigned long other_bits=0;

    for(std::string::const_iterator it=++n.begin();
        it!=n.end();
        ++it)
    {
      if(*it=='1')
        other_bits+=mask;
      else if(*it!='0')
        return 0;

      mask>>=1;
    }

    return top_bit+other_bits;
  }

  #if 0

  mp_integer mask=1;
  mask=mask << (n.size()-1);
  mp_integer result=(n[0]=='1') ? mask : 0;
  if(is_signed)
    result.negate();
  mask=mask>>1;

  for(std::string::const_iterator it=++n.begin();
      it!=n.end();
      ++it)
  {
    if(*it=='1')
      result+=mask;

    mask=mask>>1;
  }

  return result;

  #else
  if(n.find_first_not_of("01")!=std::string::npos)
    return 0;

  if(is_signed && n[0]=='1')
  {
    mp_integer result(n.c_str()+1, 2);
    result-=mp_integer(1)<<(n.size()-1);
    return result;
  }
  else
    return BigInt(n.c_str(), 2);

  #endif
}

/// bitwise binary operation over two integers, given as a functor
/// \param a: the first integer
/// \param b: the second integer
/// \param f: the function over two bits
mp_integer bitwise(
  const mp_integer &a,
  const mp_integer &b,
  std::function<bool(bool, bool)> f)
{
  const auto digits = std::max(a.digits(2), b.digits(2));

  mp_integer result = 0;
  mp_integer tmp_a = a, tmp_b = b;

  for(std::size_t i = 0; i < digits; i++)
  {
    const bool bit_a = tmp_a.is_odd();
    const bool bit_b = tmp_b.is_odd();
    const bool bit_result = f(bit_a, bit_b);
    if(bit_result)
      result += power(2, i);
    tmp_a /= 2;
    tmp_b /= 2;
  }

  return result;
}

/// bitwise 'or' of two nonnegative integers
mp_integer bitwise_or(const mp_integer &a, const mp_integer &b)
{
  PRECONDITION(!a.is_negative() && !b.is_negative());

  // fast path for small numbers
  if(a.is_ulong() && b.is_ulong())
    return a.to_ulong() | b.to_ulong();

  return bitwise(a, b, [](bool a, bool b) { return a || b; });
}

/// bitwise 'and' of two nonnegative integers
mp_integer bitwise_and(const mp_integer &a, const mp_integer &b)
{
  PRECONDITION(!a.is_negative() && !b.is_negative());

  // fast path for small numbers
  if(a.is_ulong() && b.is_ulong())
    return a.to_ulong() & b.to_ulong();

  return bitwise(a, b, [](bool a, bool b) { return a && b; });
}

/// bitwise 'xor' of two nonnegative integers
mp_integer bitwise_xor(const mp_integer &a, const mp_integer &b)
{
  PRECONDITION(!a.is_negative() && !b.is_negative());

  // fast path for small numbers
  if(a.is_ulong() && b.is_ulong())
    return a.to_ulong() ^ b.to_ulong();

  return bitwise(a, b, [](bool a, bool b) { return a != b; });
}

/// \return \p a modulo 2^\p width, in [0, 2^\p width)
static mp_integer to_unsigned(const mp_integer &a, std::size_t width)
{
  const mp_integer modulus = power(2, width);
  mp_integer result = a % modulus;
  if(result.is_negative())
    result += modulus;
  return result;
}

/// \return the two's complement value of the \p width-bit pattern
///   \p a modulo 2^\p width, in [-2^(\p width - 1), 2^(\p width - 1))
static mp_integer to_signed(const mp_integer &a, std::size_t width)
{
  const mp_integer u = to_unsigned(a, width);
  if(width != 0 && u >= power(2, width - 1))
    return u - power(2, width);
  return u;
}

/// Left shift of the \p true_size-bit pattern of \p a by \p b bits.
/// \return the shifted pattern as an unsigned number, in
///   [0, 2^\p true_size); 0 if \p b is at least \p true_size
mp_integer arith_left_shift(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size)
{
  PRECONDITION(!b.is_negative());

  if(b >= true_size)
    return 0;

  return to_unsigned(a * power(2, b), true_size);
}

/// Arithmetic right shift of the \p true_size-bit pattern of \p a by \p b
/// bits: the vacated bits are copies of bit \p true_size - 1.
/// \return the shifted pattern as a two's complement number, in
///   [-2^(\p true_size - 1), 2^(\p true_size - 1)); 0 or -1 if \p b is at
///   least \p true_size
mp_integer arith_right_shift(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size)
{
  PRECONDITION(!b.is_negative());
  PRECONDITION(true_size != 0);

  const mp_integer value = to_signed(a, true_size);

  if(b >= true_size)
    return value.is_negative() ? -1 : 0;

  // operator>> rounds toward minus infinity
  return value >> b;
}

/// Left shift of the \p true_size-bit pattern of \p a by \p b bits.
/// \return the shifted pattern as a two's complement number, in
///   [-2^(\p true_size - 1), 2^(\p true_size - 1)); 0 if \p b is at least
///   \p true_size
mp_integer logic_left_shift(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size)
{
  PRECONDITION(!b.is_negative());

  if(b >= true_size)
    return 0;

  return to_signed(a * power(2, b), true_size);
}

/// Logical right shift of the \p true_size-bit pattern of \p a by \p b
/// bits: the vacated bits are zero.
/// \return the shifted pattern as an unsigned number, in
///   [0, 2^\p true_size); 0 if \p b is at least \p true_size
mp_integer logic_right_shift(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size)
{
  PRECONDITION(!b.is_negative());

  if(b >= true_size)
    return 0;

  return to_unsigned(a, true_size) / power(2, b);
}

/// Rotation to the right of the \p true_size-bit pattern of \p a by \p b
/// bits: bit i of the result is bit (i + \p b) mod \p true_size of \p a.
/// \return the rotated pattern as an unsigned number, in [0, 2^\p true_size)
mp_integer rotate_right(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size)
{
  PRECONDITION(!b.is_negative());
  PRECONDITION(true_size != 0);

  const mp_integer value = to_unsigned(a, true_size);
  const mp_integer shift = b % true_size;
  const mp_integer split = power(2, shift);

  // the low `shift` bits move to the top
  return value / split + (value % split) * power(2, true_size - shift);
}

/// Rotation to the left of the \p true_size-bit pattern of \p a by \p b
/// bits: bit (i + \p b) mod \p true_size of the result is bit i of \p a.
/// \return the rotated pattern as an unsigned number, in [0, 2^\p true_size)
mp_integer rotate_left(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t true_size)
{
  PRECONDITION(!b.is_negative());
  PRECONDITION(true_size != 0);

  const mp_integer shift = b % true_size;
  return rotate_right(a, true_size - shift, true_size);
}
