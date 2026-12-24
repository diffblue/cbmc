/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_SOLVERS_FLOATBV_FLOAT_BV_H
#define CPROVER_SOLVERS_FLOATBV_FLOAT_BV_H

#include <util/ieee_float.h>
#include <util/std_expr.h>

#include <initializer_list>
#include <optional>
#include <utility>

class float_bvt
{
public:
  float_bvt() = default;

  /// \param nondet_NaN: a bit-vector expression of the width of the result
  ///   whose sign bit (and, with configt::ansi_ct::NaN_payload_is_nondet,
  ///   fraction bits other than the most significant one) to use for NaN
  ///   results when these are nondeterministic
  ///   (configt::ansi_ct::NaN_result_is_nondet), rather than a fresh
  ///   nondet_symbol_exprt for each operation. Each conversion uses it for
  ///   one operation only, see \ref has_nondet_NaN.
  explicit float_bvt(exprt nondet_NaN) : nondet_NaN(std::move(nondet_NaN))
  {
  }

  /// \return true iff converting \p expr (without converting its operands)
  ///   introduces a nondeterministic NaN result, i.e., iff
  ///   configt::ansi_ct::NaN_result_is_nondet holds and \p expr is an
  ///   arithmetic operation or a conversion between floating-point types
  static bool has_nondet_NaN(const exprt &expr);

  exprt operator()(const exprt &src) const
  {
    return convert(src);
  }

  exprt convert(const exprt &) const;

  static exprt negation(const exprt &, const ieee_float_spect &);
  static exprt abs(const exprt &, const ieee_float_spect &);
  static exprt is_equal(const exprt &, const exprt &, const ieee_float_spect &);
  static exprt is_zero(const exprt &);
  static exprt isnan(const exprt &, const ieee_float_spect &);
  static exprt isinf(const exprt &, const ieee_float_spect &);
  static exprt isnormal(const exprt &, const ieee_float_spect &);
  static exprt isfinite(const exprt &, const ieee_float_spect &);

  // add/sub
  exprt add_sub(
    bool subtract,
    const exprt &,
    const exprt &,
    const exprt &rm,
    const ieee_float_spect &) const;

  // mul/div
  exprt
  mul(const exprt &, const exprt &, const exprt &rm, const ieee_float_spect &)
    const;
  exprt
  div(const exprt &, const exprt &, const exprt &rm, const ieee_float_spect &)
    const;

  /// Fused multiply-add: round(multiply_lhs * multiply_rhs + addend)
  /// with a single rounding step.
  /// \param multiply_lhs: left-hand side of the multiplication
  /// \param multiply_rhs: right-hand side of the multiplication
  /// \param addend: value added to the product
  /// \param rm: IEEE 754 rounding mode
  /// \param spec: floating-point format specification
  exprt fma(
    const exprt &multiply_lhs,
    const exprt &multiply_rhs,
    const exprt &addend,
    const exprt &rm,
    const ieee_float_spect &) const;

  // conversion
  exprt from_unsigned_integer(
    const exprt &,
    const exprt &rm,
    const ieee_float_spect &) const;
  exprt from_signed_integer(
    const exprt &,
    const exprt &rm,
    const ieee_float_spect &) const;
  static exprt to_signed_integer(
    const exprt &src,
    std::size_t dest_width,
    const exprt &rm,
    const ieee_float_spect &);
  static exprt to_unsigned_integer(
    const exprt &src,
    std::size_t dest_width,
    const exprt &rm,
    const ieee_float_spect &);
  static exprt to_integer(
    const exprt &src,
    std::size_t dest_width,
    bool is_signed,
    const exprt &rm,
    const ieee_float_spect &);
  exprt conversion(
    const exprt &src,
    const exprt &rm,
    const ieee_float_spect &src_spec,
    const ieee_float_spect &dest_spec) const;

  /// Round a floating-point value to integral, IEEE 754 semantics.
  /// \param src: packed bit-vector encoding of an IEEE float of the given
  ///   `spec`.
  /// \param rm: rounding mode encoded as `ieee_floatt::rounding_modet`.
  /// \param spec: target IEEE format.
  /// \return Packed bit-vector encoding of `roundToIntegral(rm, src)`.
  ///   A NaN gives the NaN result that \ref NaN_result chooses. Other
  ///   special values (±Inf, ±0) and values whose unbiased exponent already
  ///   meets or exceeds the fraction width short-circuit to `src`.
  /// \note `float_utilst::round_to_integral` is the bvt-level mirror; keep
  ///   the two implementations in lockstep when changing the rounding
  ///   logic.
  exprt round_to_integral(
    const exprt &src,
    const exprt &rm,
    const ieee_float_spect &spec) const;

  // relations
  enum class relt { LT, LE, EQ, GT, GE };
  static exprt
  relation(const exprt &, relt rel, const exprt &, const ieee_float_spect &);

private:
  std::optional<exprt> nondet_NaN;

  /// \param spec: the format of a NaN result
  /// \return \ref nondet_NaN, or a fresh nondet_symbol_exprt of the width
  ///   of \p spec, whose bits make up a nondeterministic NaN result
  exprt nondet_NaN_bits(const ieee_float_spect &spec) const;

  /// An operand of an operation, with the properties that a NaN result
  /// depends on, see \ref NaN_result
  struct NaN_operandt
  {
    /// the operand
    exprt value;
    /// its format
    ieee_float_spect spec;
    exprt is_NaN;
    /// whether the operand is a signalling NaN, i.e., a NaN whose most
    /// significant fraction bit is clear (or set, see
    /// configt::ansi_ct::signalling_NaN_bit_is_one)
    exprt is_signalling_NaN;
  };

  /// \param src: a floating-point number in the format \p spec
  /// \param spec: the format of \p src
  /// \return \p src as an operand of an operation that may return a NaN
  static NaN_operandt
  NaN_operand(const exprt &src, const ieee_float_spect &spec);

  /// \param operand: a NaN operand
  /// \param spec: the format of the result
  /// \return \p operand, quieted, in the format \p spec: the NaN that an
  ///   operation returns when it propagates \p operand, as in constant
  ///   folding (propagated_NaN in util/ieee_float.cpp)
  static exprt
  propagated_NaN(const NaN_operandt &operand, const ieee_float_spect &spec);

  /// The NaN that an operation returns in the format \p spec, as configured
  /// in configt::ansi_ct: if NaN_operand_propagates holds and an operand is a
  /// NaN, the NaN operand that configt::ansi_ct::NaN_operand_precedence
  /// chooses, quieted and in the format \p spec (\ref propagated_NaN), and
  /// the default NaN if not; with NaN_sign_is_nondet, its sign is that of
  /// \ref nondet_NaN_bits, and with NaN_payload_is_nondet, so is the
  /// payload of an arithmetic NaN result. This mirrors
  /// float_utilst::NaN_result.
  /// \param operands: the operands of the operation, in order
  /// \param spec: the format of the result
  /// \param is_default_NaN: a condition under which the result is the
  ///   default NaN although an operand is a NaN (inf * 0 + NaN, see
  ///   configt::ansi_ct::NaN_inf_zero_rule)
  /// \return the NaN result
  exprt NaN_result(
    std::initializer_list<NaN_operandt> operands,
    const ieee_float_spect &spec,
    const exprt &is_default_NaN = false_exprt{}) const;

  /// The NaN that a multiplication or division with the operands \p op1
  /// and \p op2 returns in the format \p spec: the one that \ref NaN_result
  /// chooses, but with the sign \p product_sign if no operand is a NaN
  /// (0 * inf, 0 / 0, inf / inf) and
  /// configt::ansi_ct::invalid_product_NaN_has_product_sign holds (and the
  /// NaN result is not nondeterministic, see
  /// configt::ansi_ct::NaN_result_is_nondet). This mirrors
  /// float_utilst::product_NaN.
  /// \param op1: the first operand
  /// \param op2: the second operand
  /// \param product_sign: the sign of the product or quotient of numbers
  ///   with the signs of the operands
  /// \param spec: the format of the result
  /// \return the NaN result
  exprt product_NaN(
    const NaN_operandt &op1,
    const NaN_operandt &op2,
    const exprt &product_sign,
    const ieee_float_spect &spec) const;

  // helpers
  static ieee_float_spect get_spec(const exprt &);
  // still biased
  static exprt get_exponent(const exprt &, const ieee_float_spect &);
  // without hidden bit
  static exprt get_fraction(const exprt &, const ieee_float_spect &);
  static exprt sign_bit(const exprt &);

  static exprt exponent_all_ones(const exprt &, const ieee_float_spect &);
  static exprt exponent_all_zeros(const exprt &, const ieee_float_spect &);
  static exprt fraction_all_zeros(const exprt &, const ieee_float_spect &);

  struct rounding_mode_bitst
  {
    // these are mutually exclusive, obviously
    exprt round_to_even;
    exprt round_to_zero;
    exprt round_to_plus_inf;
    exprt round_to_minus_inf;
    exprt round_to_away;

    void get(const exprt &rm);
    explicit rounding_mode_bitst(const exprt &rm) { get(rm); }
  };

  /// Whether to round up the magnitude of a value with sign \p sign, given
  /// the lowest bit \p lsb that is kept, the highest bit \p rbit that is
  /// dropped, and whether any other dropped bit is set (\p sticky).
  static exprt round_up(
    const rounding_mode_bitst &,
    const exprt &sign,
    const exprt &lsb,
    const exprt &rbit,
    const exprt &sticky);

  // unpacked
  static void normalization_shift(exprt &fraction, exprt &exponent);
  static void denormalization_shift(
    exprt &fraction,
    exprt &exponent,
    const ieee_float_spect &);

  static exprt add_bias(const exprt &exponent, const ieee_float_spect &);
  static exprt sub_bias(const exprt &exponent, const ieee_float_spect &);

  static exprt limit_distance(const exprt &dist, mp_integer limit);

  struct unpacked_floatt
  {
    exprt sign, infinity, zero, NaN;
    exprt fraction, exponent;

    unpacked_floatt():
      sign(false_exprt()),
      infinity(false_exprt()),
      zero(false_exprt()),
      NaN(false_exprt())
    {
    }
  };

  // This has a biased exponent (unsigned)
  // and an _implicit_ hidden bit.
  struct biased_floatt:public unpacked_floatt
  {
  };

  // The hidden bit is explicit,
  // and the exponent is not biased (signed)
  struct unbiased_floatt:public unpacked_floatt
  {
  };

  static biased_floatt bias(const unbiased_floatt &, const ieee_float_spect &);

  // this takes unpacked format, and returns packed
  exprt rounder(
    const unbiased_floatt &,
    const exprt &rm,
    const ieee_float_spect &) const;
  static exprt pack(const biased_floatt &, const ieee_float_spect &);
  static unbiased_floatt unpack(const exprt &, const ieee_float_spect &);

  static void round_fraction(
    unbiased_floatt &result,
    const rounding_mode_bitst &,
    const ieee_float_spect &);
  static void round_exponent(
    unbiased_floatt &result,
    const rounding_mode_bitst &,
    const ieee_float_spect &);

  // rounding decision for fraction
  static exprt fraction_rounding_decision(
    const std::size_t dest_bits,
    const exprt sign,
    const exprt &fraction,
    const rounding_mode_bitst &);

  // helpers for adder

  // computes src1.exponent-src2.exponent with extension
  static exprt
  subtract_exponents(const unbiased_floatt &src1, const unbiased_floatt &src2);

  // computes the "sticky-bit"
  static exprt
  sticky_right_shift(const exprt &op, const exprt &dist, exprt &sticky);
};

inline exprt float_bv(const exprt &src)
{
  return float_bvt()(src);
}

#endif // CPROVER_SOLVERS_FLOATBV_FLOAT_BV_H
