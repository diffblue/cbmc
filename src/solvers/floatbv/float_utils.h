/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_SOLVERS_FLOATBV_FLOAT_UTILS_H
#define CPROVER_SOLVERS_FLOATBV_FLOAT_UTILS_H

#include <util/ieee_float.h>

#include <solvers/flattening/bv_utils.h>

#include <initializer_list>

/// Width of the signed bit-vector in which floating-point division
/// (float_utilst::div and float_bvt::div) subtracts the exponents of its
/// operands and then adds spec.f. The result lies in
/// [1 - 2 * bias, 2 * bias - 1 + spec.f], i.e., its magnitude is less than
/// 2^spec.e + spec.f, which max(spec.e, address_bits(spec.f)) + 2 bits cover.
/// \param spec: the format of the operands
/// \return The width of the exponent arithmetic
std::size_t float_div_exponent_width(const ieee_float_spect &spec);

class float_utilst
{
public:
  struct rounding_mode_bitst
  {
  public:
    // these are mutually exclusive, obviously
    literalt round_to_even;
    literalt round_to_zero;
    literalt round_to_plus_inf;
    literalt round_to_minus_inf;
    literalt round_to_away;

    rounding_mode_bitst()
      : round_to_even(const_literal(true)),
        round_to_zero(const_literal(false)),
        round_to_plus_inf(const_literal(false)),
        round_to_minus_inf(const_literal(false)),
        round_to_away(const_literal(false))
    {
    }

    void set(const ieee_floatt::rounding_modet mode)
    {
      round_to_even = round_to_zero = round_to_plus_inf = round_to_minus_inf =
        round_to_away = const_literal(false);

      switch(mode)
      {
      case ieee_floatt::ROUND_TO_EVEN:
        round_to_even=const_literal(true);
        break;

      case ieee_floatt::ROUND_TO_MINUS_INF:
        round_to_minus_inf=const_literal(true);
        break;

      case ieee_floatt::ROUND_TO_PLUS_INF:
        round_to_plus_inf=const_literal(true);
        break;

      case ieee_floatt::ROUND_TO_ZERO:
        round_to_zero=const_literal(true);
        break;

      case ieee_floatt::ROUND_TO_AWAY:
        round_to_away = const_literal(true);
        break;

      case ieee_floatt::NONDETERMINISTIC:
      case ieee_floatt::UNKNOWN:
        UNREACHABLE;
      }
    }
  };

  rounding_mode_bitst rounding_mode_bits;

  explicit float_utilst(propt &_prop):
    prop(_prop),
    bv_utils(_prop)
  {
  }

  float_utilst(propt &_prop, const floatbv_typet &type):
    spec(ieee_float_spect(type)),
    prop(_prop),
    bv_utils(_prop)
  {
  }

  void set_rounding_mode(const bvt &);

  virtual ~float_utilst()
  {
  }

  ieee_float_spect spec;

  /// \param src: a value in the format \ref spec
  /// \return the encoding of \p src; a NaN keeps its sign and payload
  bvt build_constant(const ieee_float_valuet &src);

  static inline literalt sign_bit(const bvt &src)
  {
    // this is the top bit
    return src[src.size()-1];
  }

  // extraction
  bvt get_exponent(const bvt &); // still biased
  bvt get_fraction(const bvt &); // without hidden bit
  literalt is_normal(const bvt &);
  literalt is_zero(const bvt &); // this returns true on both 0 and -0
  literalt is_infinity(const bvt &);
  literalt is_plus_inf(const bvt &);
  literalt is_minus_inf(const bvt &);
  literalt is_NaN(const bvt &);

  // add/sub
  virtual bvt add_sub(const bvt &src1, const bvt &src2, bool subtract);

  bvt add(const bvt &src1, const bvt &src2)
  {
    return add_sub(src1, src2, false);
  }

  bvt sub(const bvt &src1, const bvt &src2)
  {
    return add_sub(src1, src2, true);
  }

  // mul/div/rem
  virtual bvt mul(const bvt &src1, const bvt &src2);
  virtual bvt div(const bvt &src1, const bvt &src2);
  virtual bvt rem(const bvt &src1, const bvt &src2);

  /// Fused multiply-add: round(multiply_lhs * multiply_rhs + addend)
  /// with a single rounding step.
  /// \param multiply_lhs: left-hand side of the multiplication
  /// \param multiply_rhs: right-hand side of the multiplication
  /// \param addend: value added to the product
  bvt fma(const bvt &multiply_lhs, const bvt &multiply_rhs, const bvt &addend);

  bvt abs(const bvt &);
  bvt negate(const bvt &);

  // conversion
  bvt from_unsigned_integer(const bvt &);
  bvt from_signed_integer(const bvt &);
  bvt to_integer(const bvt &src, std::size_t int_width, bool is_signed);
  bvt to_signed_integer(const bvt &src, std::size_t int_width);
  bvt to_unsigned_integer(const bvt &src, std::size_t int_width);
  bvt conversion(const bvt &src, const ieee_float_spect &dest_spec);
  bvt round_to_integral(const bvt &);

  // relations
  enum class relt { LT, LE, EQ, GT, GE };
  literalt relation(const bvt &src1, relt rel, const bvt &src2);

  // constants
  ieee_float_valuet get(const bvt &) const;

  // helpers
  literalt exponent_all_ones(const bvt &);
  literalt exponent_all_zeros(const bvt &);
  literalt fraction_all_zeros(const bvt &);

  // debugging hooks
  bvt debug1(const bvt &op0, const bvt &op1);
  bvt debug2(const bvt &op0, const bvt &op1);

protected:
  propt &prop;
  bv_utilst bv_utils;

  /// Whether to round up the magnitude of a value with sign \p sign, given
  /// the lowest bit \p lsb that is kept, the highest bit \p rbit that is
  /// dropped, and whether any other dropped bit is set (\p sticky).
  literalt
  round_up(literalt sign, literalt lsb, literalt rbit, literalt sticky);

  // unpacked
  virtual void normalization_shift(bvt &fraction, bvt &exponent);
  void denormalization_shift(bvt &fraction, bvt &exponent);

  bvt add_bias(const bvt &exponent);
  bvt sub_bias(const bvt &exponent);

  bvt limit_distance(const bvt &dist, mp_integer limit);

  struct unpacked_floatt
  {
    literalt sign, infinity, zero, NaN;
    bvt fraction, exponent;

    unpacked_floatt():
      sign(const_literal(false)),
      infinity(const_literal(false)),
      zero(const_literal(false)),
      NaN(const_literal(false))
    {
    }
  };

  // this has a biased exponent
  // and an _implicit_ hidden bit
  struct biased_floatt:public unpacked_floatt
  {
  };

  // the hidden bit is explicit,
  // and the exponent is not biased
  struct unbiased_floatt:public unpacked_floatt
  {
  };

  /// An operand of an operation, with the properties that a NaN result
  /// depends on, see \ref NaN_result
  struct NaN_operandt
  {
    /// the operand
    bvt value;
    /// its format
    ieee_float_spect spec;
    literalt is_NaN;
    /// whether the operand is a signalling NaN, i.e., a NaN whose most
    /// significant fraction bit is clear (or set, see
    /// configt::ansi_ct::signalling_NaN_bit_is_one)
    literalt is_signalling_NaN;
  };

  /// \param src: a floating-point number in the format \ref spec
  /// \param src_is_NaN: is_NaN(src)
  /// \return \p src as an operand of an operation that may return a NaN
  NaN_operandt NaN_operand(const bvt &src, literalt src_is_NaN);

  /// \param operand: a NaN operand
  /// \return \p operand, quieted, in the format \ref spec: the NaN that an
  ///   operation returns when it propagates \p operand, as in constant
  ///   folding (propagated_NaN in util/ieee_float.cpp)
  bvt propagated_NaN(const NaN_operandt &operand);

  /// The NaN that an operation returns in the format \ref spec, as
  /// configured in configt::ansi_ct: if NaN_operand_propagates holds and an
  /// operand is a NaN, the NaN operand that
  /// configt::ansi_ct::NaN_operand_precedence chooses, quieted and in the
  /// format \ref spec (\ref propagated_NaN), and the default NaN if not;
  /// with NaN_sign_is_nondet, its sign is a fresh variable, and with
  /// NaN_payload_is_nondet, the result is \ref nondet_NaN_result. Constant
  /// folding (ieee_floatt) implements the same rule.
  /// \param operands: the operands of the operation, in order
  /// \param is_default_NaN: a condition under which the result is the
  ///   default NaN although an operand is a NaN (inf * 0 + NaN, see
  ///   configt::ansi_ct::NaN_inf_zero_rule)
  /// \return the NaN result
  bvt NaN_result(
    std::initializer_list<NaN_operandt> operands,
    literalt is_default_NaN = const_literal(false));

  /// \param operands: the operands of the operation
  /// \return a NaN result in the format \ref spec with a nondeterministic
  ///   sign and payload, as configt::ansi_ct::NaN_payload_is_nondet
  ///   describes: the canonical NaN if all NaN operands are canonical, and
  ///   an arithmetic NaN otherwise
  bvt nondet_NaN_result(std::initializer_list<NaN_operandt> operands);

  /// The NaN that a multiplication or division with the operands \p op1
  /// and \p op2 returns: the one that \ref NaN_result chooses, but with the
  /// sign \p product_sign if no operand is a NaN (0 * inf, 0 / 0,
  /// inf / inf) and configt::ansi_ct::invalid_product_NaN_has_product_sign
  /// holds (and the NaN result is not nondeterministic, see
  /// configt::ansi_ct::NaN_result_is_nondet). Constant folding (ieee_floatt)
  /// implements the same rule.
  /// \param op1: the first operand
  /// \param op2: the second operand
  /// \param product_sign: the sign of the product or quotient of numbers
  ///   with the signs of the operands
  /// \return the NaN result
  bvt product_NaN(
    const NaN_operandt &op1,
    const NaN_operandt &op2,
    literalt product_sign);

  unbiased_floatt unpack(const bvt &);
  biased_floatt bias(const unbiased_floatt &);

  // takes unpacked, returns unpacked
  unbiased_floatt rounder(const unbiased_floatt &);

  // this takes unpacked format, and returns packed
  bvt round_and_pack(const unbiased_floatt &);
  bvt pack(const biased_floatt &);

  void round_fraction(unbiased_floatt &result);
  void round_exponent(unbiased_floatt &result);

  // rounding decision for fraction
  literalt fraction_rounding_decision(
    const std::size_t dest_bits,
    const literalt sign,
    const bvt &fraction);

  // helpers for adder

  // computes src1.exponent-src2.exponent with extension
  bvt subtract_exponents(
    const unbiased_floatt &src1,
    const unbiased_floatt &src2);

  // computes the "sticky-bit"
  bvt sticky_right_shift(
    const bvt &op,
    const bvt &dist,
    literalt &sticky);
};

#endif // CPROVER_SOLVERS_FLOATBV_FLOAT_UTILS_H
