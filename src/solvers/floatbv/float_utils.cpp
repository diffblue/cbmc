/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "float_utils.h"

#include <util/arith_tools.h>
#include <util/config.h>

#include <algorithm>

void float_utilst::set_rounding_mode(const bvt &src)
{
  bvt round_to_even=
    bv_utils.build_constant(ieee_floatt::ROUND_TO_EVEN, src.size());
  bvt round_to_plus_inf=
    bv_utils.build_constant(ieee_floatt::ROUND_TO_PLUS_INF, src.size());
  bvt round_to_minus_inf=
    bv_utils.build_constant(ieee_floatt::ROUND_TO_MINUS_INF, src.size());
  bvt round_to_zero=
    bv_utils.build_constant(ieee_floatt::ROUND_TO_ZERO, src.size());
  bvt round_to_away =
    bv_utils.build_constant(ieee_floatt::ROUND_TO_AWAY, src.size());

  rounding_mode_bits.round_to_even=bv_utils.equal(src, round_to_even);
  rounding_mode_bits.round_to_plus_inf=bv_utils.equal(src, round_to_plus_inf);
  rounding_mode_bits.round_to_minus_inf=bv_utils.equal(src, round_to_minus_inf);
  rounding_mode_bits.round_to_zero=bv_utils.equal(src, round_to_zero);
  rounding_mode_bits.round_to_away = bv_utils.equal(src, round_to_away);
}

float_utilst::NaN_operandt
float_utilst::NaN_operand(const bvt &src, literalt src_is_NaN)
{
  PRECONDITION(src.size() == spec.width());
  const literalt msb = src[spec.f - 1];
  return {
    src,
    spec,
    src_is_NaN,
    prop.land(
      src_is_NaN, config.ansi_c.signalling_NaN_bit_is_one ? msb : !msb)};
}

bvt float_utilst::propagated_NaN(const NaN_operandt &operand)
{
  const std::size_t operand_f = operand.spec.f;
  bvt fraction(operand.value.begin(), operand.value.begin() + operand_f);

  // Quieted, for a NaN operand, which is the only one this result is used
  // for: the most significant fraction bit is set, or, if
  // signalling_NaN_bit_is_one holds, it is clear, and the second one is set
  // if the first one was and quieting_sets_second_NaN_bit holds.
  if(!config.ansi_c.signalling_NaN_bit_is_one)
    fraction.back() = const_literal(true);
  else
  {
    if(operand_f >= 2 && config.ansi_c.quieting_sets_second_NaN_bit)
      fraction[operand_f - 2] =
        prop.lor(fraction[operand_f - 2], fraction.back());
    fraction.back() = const_literal(false);
  }

  // aligned at the most significant bit, or the default NaN of a wider
  // format (see propagated_NaN in util/ieee_float.cpp)
  if(spec.f >= operand_f)
  {
    bvt widened =
      bv_utils.concatenate(bv_utils.zeros(spec.f - operand_f), fraction);
    if(spec.f > operand_f && config.ansi_c.default_NaN_widens_to_default_NaN)
    {
      const literalt is_default = bv_utils.equal(
        fraction,
        bv_utils.build_constant(
          ieee_float_valuet::default_NaN(operand.spec).get_fraction(),
          operand_f));
      widened = bv_utils.select(
        is_default,
        bv_utils.build_constant(
          ieee_float_valuet::default_NaN(spec).get_fraction(), spec.f),
        widened);
    }
    fraction = widened;
  }
  else
    fraction.erase(fraction.begin(), fraction.begin() + (operand_f - spec.f));

  // a NaN rather than an infinity, which only the conversion of a quiet NaN
  // to a narrower format, quieting without quieting_sets_second_NaN_bit, or
  // a format with a single fraction bit, may require if
  // signalling_NaN_bit_is_one holds (see propagated_NaN in
  // util/ieee_float.cpp)
  if(
    config.ansi_c.signalling_NaN_bit_is_one &&
    (spec.f < operand_f || operand_f < 2 ||
     !config.ansi_c.quieting_sets_second_NaN_bit))
  {
    const std::size_t bit = spec.f >= 2 ? spec.f - 2 : 0;
    fraction[bit] = prop.lor(fraction[bit], bv_utils.is_zero(fraction));
  }

  bvt result = fraction;
  result.resize(spec.width(), const_literal(true));
  result.back() = sign_bit(operand.value);
  return result;
}

bvt float_utilst::NaN_result(
  std::initializer_list<NaN_operandt> operands,
  literalt is_default_NaN)
{
  if(config.ansi_c.NaN_payload_is_nondet)
    return nondet_NaN_result(operands);

  const bvt default_NaN = bv_utils.build_constant(
    ieee_float_valuet::default_NaN(spec).pack(), spec.width());
  bvt result = default_NaN;

  if(config.ansi_c.NaN_operand_propagates && operands.size() != 0)
  {
    const auto precedence =
      config.ansi_c.NaN_operand_precedence(operands.size());
    std::vector<bvt> propagated;
    for(const auto &operand : operands)
      propagated.push_back(propagated_NaN(operand));
    const auto operand = [&operands](std::size_t index) -> const NaN_operandt &
    { return *(operands.begin() + index); };

    // the first NaN operand in the order of precedence ...
    for(auto it = precedence.order.rbegin(); it != precedence.order.rend();
        ++it)
    {
      result = bv_utils.select(operand(*it).is_NaN, propagated[*it], result);
    }

    // ... unless a signalling one takes precedence
    if(precedence.signalling_first)
    {
      for(auto it = precedence.order.rbegin(); it != precedence.order.rend();
          ++it)
      {
        result = bv_utils.select(
          operand(*it).is_signalling_NaN, propagated[*it], result);
      }
    }

    result = bv_utils.select(is_default_NaN, default_NaN, result);
  }

  if(config.ansi_c.NaN_sign_is_nondet)
    result.back() = prop.new_variable();

  return result;
}

bvt float_utilst::nondet_NaN_result(
  std::initializer_list<NaN_operandt> operands)
{
  // whether the payloads of all NaN operands are canonical
  bvt canonical_or_not_NaN;
  for(const auto &operand : operands)
  {
    const bvt fraction(
      operand.value.begin(), operand.value.begin() + operand.spec.f);
    const bvt others(fraction.begin(), fraction.end() - 1);
    const literalt is_canonical = prop.land(fraction.back(), !prop.lor(others));
    canonical_or_not_NaN.push_back(prop.lor(!operand.is_NaN, is_canonical));
  }
  const literalt all_canonical = prop.land(canonical_or_not_NaN);

  // the canonical NaN, or an arithmetic NaN: the most significant fraction
  // bit is set, and the others are nondeterministic
  bvt result(spec.width(), const_literal(true));
  for(std::size_t i = 0; i + 1 < spec.f; ++i)
    result[i] = prop.land(!all_canonical, prop.new_variable());
  result.back() = prop.new_variable();
  return result;
}

bvt float_utilst::product_NaN(
  const NaN_operandt &op1,
  const NaN_operandt &op2,
  literalt product_sign)
{
  bvt result = NaN_result({op1, op2});

  if(
    !config.ansi_c.invalid_product_NaN_has_product_sign ||
    config.ansi_c.NaN_result_is_nondet())
  {
    return result;
  }

  // without NaN operands, the result is the default NaN
  result.back() =
    prop.lselect(prop.lor(op1.is_NaN, op2.is_NaN), result.back(), product_sign);
  return result;
}

bvt float_utilst::from_signed_integer(const bvt &src)
{
  unbiased_floatt result;

  // we need to convert negative integers
  result.sign=sign_bit(src);

  result.fraction=bv_utils.absolute_value(src);

  // build an exponent (unbiased) -- this is signed!
  result.exponent =
    bv_utils.build_constant(src.size() - 1, address_bits(src.size()) + 1);

  return round_and_pack(result);
}

bvt float_utilst::from_unsigned_integer(const bvt &src)
{
  unbiased_floatt result;

  result.fraction=src;

  // build an exponent (unbiased) -- this is signed!
  result.exponent =
    bv_utils.build_constant(src.size() - 1, address_bits(src.size()) + 1);

  result.sign=const_literal(false);

  return round_and_pack(result);
}

bvt float_utilst::to_signed_integer(
  const bvt &src,
  std::size_t dest_width)
{
  return to_integer(src, dest_width, true);
}

bvt float_utilst::to_unsigned_integer(
  const bvt &src,
  std::size_t dest_width)
{
  return to_integer(src, dest_width, false);
}

bvt float_utilst::to_integer(
  const bvt &src,
  std::size_t dest_width,
  bool is_signed)
{
  PRECONDITION(src.size() == spec.width());

  // The following is the usual case in ANSI-C, and we optimize for that.
  PRECONDITION(rounding_mode_bits.round_to_zero.is_true());

  // Keep in sync with float_bvt::to_integer — the body below is a
  // line-for-line translation of that function between the
  // literalt/bvt and exprt APIs.

  const unbiased_floatt unpacked = unpack(src);

  bvt fraction = unpacked.fraction;

  if(dest_width > fraction.size())
  {
    bvt lsb_extension =
      bv_utils.build_constant(0U, dest_width - fraction.size());
    fraction.insert(
      fraction.begin(), lsb_extension.begin(), lsb_extension.end());
  }

  // if the exponent is positive, shift right by (fraction.size() - 1) minus
  // the exponent. The shift distance is built in a bit-vector wide enough to
  // hold both `fraction.size() - 1` and the (sign-extended) exponent, so it
  // does not wrap for wide destination types -- e.g. a narrow source such as
  // _Float16 (spec.e = 5) converted to a 64-bit integer. Keep in sync with
  // float_bvt::to_integer.
  const std::size_t distance_width =
    std::max(unpacked.exponent.size(), address_bits(fraction.size()) + 1);
  bvt offset = bv_utils.build_constant(fraction.size() - 1, distance_width);
  bvt distance = bv_utils.sub(
    offset, bv_utils.sign_extension(unpacked.exponent, distance_width));
  bvt shift_result =
    bv_utils.shift(fraction, bv_utilst::shiftt::SHIFT_LRIGHT, distance);

  // if the exponent is negative, we have zero anyways
  bvt result = shift_result;
  literalt exponent_sign = unpacked.exponent[unpacked.exponent.size() - 1];

  for(std::size_t i = 0; i < result.size(); i++)
    result[i] = prop.land(result[i], !exponent_sign);

  // chop out the right number of bits from the result
  if(result.size() > dest_width)
  {
    result.resize(dest_width);
  }

  INVARIANT(
    result.size() == dest_width,
    "result bitvector width should equal the destination bitvector width");

  // if signed, apply sign.
  if(is_signed)
    result = bv_utils.cond_negate(result, unpacked.sign);
  else
  {
    // It's unclear what the behaviour for negative floats
    // to integer shall be.
  }

  return result;
}

bvt float_utilst::build_constant(const ieee_float_valuet &src)
{
  // pack(bias(...)) would replace the payload of a NaN with that of the
  // default NaN
  if(src.is_NaN())
    return bv_utils.build_constant(src.pack(), spec.width());

  unbiased_floatt result;

  result.sign=const_literal(src.get_sign());
  result.NaN=const_literal(src.is_NaN());
  result.infinity=const_literal(src.is_infinity());
  result.exponent=bv_utils.build_constant(src.get_exponent(), spec.e);
  result.fraction=bv_utils.build_constant(src.get_fraction(), spec.f+1);

  return pack(bias(result));
}

literalt float_utilst::round_up(
  literalt sign,
  literalt lsb,
  literalt rbit,
  literalt sticky)
{
  // clang-format off
  return prop.lselect(rounding_mode_bits.round_to_even,
    prop.land(rbit, prop.lor(lsb, sticky)),
  prop.lselect(rounding_mode_bits.round_to_away, rbit,
  prop.lselect(rounding_mode_bits.round_to_plus_inf,
    prop.land(!sign, prop.lor(rbit, sticky)),
  prop.lselect(rounding_mode_bits.round_to_minus_inf,
    prop.land(sign, prop.lor(rbit, sticky)),
    const_literal(false)))));
  // clang-format on
}

/// Round a floating-point value to integral, IEEE 754 semantics.
///
/// Bvt-level mirror of `float_bvt::round_to_integral` (see the Doxygen on
/// that method for the algorithm). Both implement the same algorithm, using
/// the `exprt` and the `literalt`/`bvt` API, respectively; keep them in
/// lockstep when changing the rounding logic. Here, the bits that the
/// algorithm needs are obtained from a single shift, `1 << drop`.
bvt float_utilst::round_to_integral(const bvt &src)
{
  PRECONDITION(src.size() == spec.width());
  const std::size_t width = spec.width();
  const literalt sign = sign_bit(src);

  const literalt is_NaN_src = is_NaN(src);
  const literalt is_special =
    prop.lor({is_zero(src), is_NaN_src, is_infinity(src)});

  // The unbiased exponent is compared with, and subtracted from, spec.f,
  // which need not be representable in spec.e bits (for example, for
  // __CPROVER_floatbv[28][23]). Hence compute it with more bits.
  const std::size_t exp_width = std::max(spec.e, address_bits(spec.f)) + 2;
  const bvt biased_exp = get_exponent(src);
  const bvt exponent = bv_utils.sub(
    bv_utils.select(
      bv_utils.is_zero(biased_exp),
      bv_utils.build_constant(1, exp_width),
      bv_utils.zero_extension(biased_exp, exp_width)),
    bv_utils.build_constant(spec.bias(), exp_width));
  const literalt exp_ge_f = !bv_utils.signed_less_than(
    exponent, bv_utils.build_constant(spec.f, exp_width));

  // magnitudes of non-NaN values order like their unsigned encodings
  bvt magnitude = src;
  magnitude.back() = const_literal(false);
  ieee_floatt one_float{spec, ieee_floatt::ROUND_TO_ZERO};
  one_float.from_integer(1);
  ieee_floatt half_float{spec, ieee_floatt::ROUND_TO_ZERO};
  half_float.build(1, -1);
  const bvt one_packed = build_constant(one_float);
  const bvt half_packed = build_constant(half_float);
  const literalt abs_lt_1 = bv_utils.unsigned_less_than(magnitude, one_packed);

  // |x| >= 1: the unit is 1 << drop, where drop = f - exponent is in [1, f]
  // unless one of the other cases applies. Only the exp_width low bits of
  // the distance are non-constant, which keeps the shifter small.
  const bvt drop = bv_utils.zero_extension(
    bv_utils.sub(bv_utils.build_constant(spec.f, exp_width), exponent), width);
  const bvt unit_ge1 = bv_utils.shift(
    bv_utils.build_constant(1, width), bv_utilst::shiftt::SHIFT_LEFT, drop);
  // low_mask_ge1 = unit_ge1 - 1, i.e., the bits below the one set bit
  bvt low_mask_ge1(width, const_literal(false));
  for(std::size_t i = width - 1; i > 0; --i)
    low_mask_ge1[i - 1] = prop.lor(unit_ge1[i], low_mask_ge1[i]);
  bvt lsb_bits, rbit_bits, sticky_bits;
  for(std::size_t i = 0; i < width; ++i)
  {
    lsb_bits.push_back(prop.land(src[i], unit_ge1[i]));
    if(i + 1 < width)
    {
      rbit_bits.push_back(prop.land(src[i], unit_ge1[i + 1]));
      sticky_bits.push_back(prop.land(src[i], low_mask_ge1[i + 1]));
    }
  }

  // |x| < 1: the unit is 1
  const literalt rbit_lt1 =
    !bv_utils.unsigned_less_than(magnitude, half_packed);
  const literalt sticky_lt1 = !bv_utils.equal(magnitude, half_packed);

  bvt magnitude_mask(width, const_literal(true));
  magnitude_mask.back() = const_literal(false);
  const bvt low_mask = bv_utils.select(abs_lt_1, magnitude_mask, low_mask_ge1);
  const bvt unit = bv_utils.select(abs_lt_1, one_packed, unit_ge1);
  const literalt inc = round_up(
    sign,
    prop.land(!abs_lt_1, prop.lor(lsb_bits)),
    prop.lselect(abs_lt_1, rbit_lt1, prop.lor(rbit_bits)),
    prop.lselect(abs_lt_1, sticky_lt1, prop.lor(sticky_bits)));

  bvt masked(width);
  for(std::size_t i = 0; i < width; ++i)
    masked[i] = prop.land(src[i], !low_mask[i]);
  const bvt result = bv_utils.select(inc, bv_utils.add(masked, unit), masked);

  return bv_utils.select(
    is_NaN_src,
    NaN_result({NaN_operand(src, is_NaN_src)}),
    bv_utils.select(prop.lor(is_special, exp_ge_f), src, result));
}

bvt float_utilst::conversion(
  const bvt &src,
  const ieee_float_spect &dest_spec)
{
  PRECONDITION(src.size() == spec.width());

  #if 1
  // Catch the special case in which we extend,
  // e.g. single to double.
  // In this case, rounding can be avoided,
  // but a denormal number may be come normal.
  // Be careful to exclude the difficult case
  // when denormalised numbers in the old format
  // can be converted to denormalised numbers in the
  // new format.  Note that this is rare and will only
  // happen with very non-standard formats.

  int sourceSmallestNormalExponent=-((1 << (spec.e - 1)) - 1);
  int sourceSmallestDenormalExponent =
    sourceSmallestNormalExponent - spec.f;

  // Using the fact that f doesn't include the hidden bit

  int destSmallestNormalExponent=-((1 << (dest_spec.e - 1)) - 1);

  if(dest_spec.e>=spec.e &&
     dest_spec.f>=spec.f &&
     !(sourceSmallestDenormalExponent < destSmallestNormalExponent))
  {
    unbiased_floatt unpacked_src=unpack(src);
    const NaN_operandt NaN_src = NaN_operand(src, unpacked_src.NaN);
    unbiased_floatt result;

    // the fraction gets zero-padded
    std::size_t padding=dest_spec.f-spec.f;
    result.fraction=
      bv_utils.concatenate(bv_utils.zeros(padding), unpacked_src.fraction);

    // the exponent gets sign-extended
    result.exponent=
      bv_utils.sign_extension(unpacked_src.exponent, dest_spec.e);

    // if the number was denormal and is normal in the new format,
    // normalise it!
    if(dest_spec.e > spec.e)
    {
      normalization_shift(result.fraction, result.exponent);
      // normalization_shift unconditionally extends the exponent size to avoid
      // arithmetic overflow, but this cannot have happened here as the exponent
      // had already been extended to dest_spec's size
      result.exponent.resize(dest_spec.e);
    }

    // the flags get copied
    result.NaN=unpacked_src.NaN;
    result.infinity=unpacked_src.infinity;
    result.sign = unpacked_src.sign;

    // no rounding needed!
    spec=dest_spec;
    return bv_utils.select(
      result.NaN, NaN_result({NaN_src}), pack(bias(result)));
  }
  else // NOLINT(readability/braces)
  #endif
  {
    // we actually need to round
    unbiased_floatt result=unpack(src);
    const NaN_operandt NaN_src = NaN_operand(src, result.NaN);
    spec=dest_spec;
    return bv_utils.select(
      result.NaN, NaN_result({NaN_src}), round_and_pack(result));
  }
}

literalt float_utilst::is_normal(const bvt &src)
{
  return prop.land(
           !exponent_all_zeros(src),
           !exponent_all_ones(src));
}

/// Subtracts the exponents
bvt float_utilst::subtract_exponents(
  const unbiased_floatt &src1,
  const unbiased_floatt &src2)
{
  // extend both
  bvt extended_exponent1=
    bv_utils.sign_extension(src1.exponent, src1.exponent.size()+1);
  bvt extended_exponent2=
    bv_utils.sign_extension(src2.exponent, src2.exponent.size()+1);

  PRECONDITION(extended_exponent1.size() == extended_exponent2.size());

  // compute shift distance (here is the subtraction)
  return bv_utils.sub(extended_exponent1, extended_exponent2);
}

bvt float_utilst::add_sub(
  const bvt &src1,
  const bvt &src2,
  bool subtract)
{
  unbiased_floatt unpacked1=unpack(src1);
  unbiased_floatt unpacked2=unpack(src2);

  // A NaN result: a NaN subtrahend is not negated.
  const bvt NaN = NaN_result(
    {NaN_operand(src1, unpacked1.NaN), NaN_operand(src2, unpacked2.NaN)});

  // subtract?
  if(subtract)
    unpacked2.sign=!unpacked2.sign;

  // figure out which operand has the bigger exponent
  const bvt exponent_difference=subtract_exponents(unpacked1, unpacked2);
  literalt src2_bigger=exponent_difference.back();

  const bvt bigger_exponent=
    bv_utils.select(src2_bigger, unpacked2.exponent, unpacked1.exponent);

  // swap fractions as needed
  const bvt new_fraction1=
    bv_utils.select(src2_bigger, unpacked2.fraction, unpacked1.fraction);

  const bvt new_fraction2=
    bv_utils.select(src2_bigger, unpacked1.fraction, unpacked2.fraction);

  // compute distance
  const bvt distance=bv_utils.absolute_value(exponent_difference);

  // limit the distance: shifting more than f+3 bits is unnecessary
  const bvt limited_dist=limit_distance(distance, spec.f+3);

  // pad fractions with 2 zeros from below
  const bvt fraction1_padded=
    bv_utils.concatenate(bv_utils.zeros(3), new_fraction1);
  const bvt fraction2_padded=
    bv_utils.concatenate(bv_utils.zeros(3), new_fraction2);

  // shift new_fraction2
  literalt sticky_bit;
  const bvt fraction1_shifted=fraction1_padded;
  const bvt fraction2_shifted=sticky_right_shift(
    fraction2_padded, limited_dist, sticky_bit);

  // sticky bit: or of the bits lost by the right-shift
  bvt fraction2_stickied=fraction2_shifted;
  fraction2_stickied[0]=prop.lor(fraction2_shifted[0], sticky_bit);

  // need to have two extra fraction bits for addition and rounding
  const bvt fraction1_ext=
    bv_utils.zero_extension(fraction1_shifted, fraction1_shifted.size()+2);
  const bvt fraction2_ext=
    bv_utils.zero_extension(fraction2_stickied, fraction2_stickied.size()+2);

  unbiased_floatt result;

  // now add/sub them
  literalt subtract_lit=prop.lxor(unpacked1.sign, unpacked2.sign);
  result.fraction=
    bv_utils.add_sub(fraction1_ext, fraction2_ext, subtract_lit);

  // sign of result
  literalt fraction_sign=result.fraction.back();
  result.fraction=bv_utils.absolute_value(result.fraction);

  result.exponent=bigger_exponent;

  // adjust the exponent for the fact that we added two bits to the fraction
  result.exponent=
    bv_utils.add(
      bv_utils.sign_extension(result.exponent, result.exponent.size()+1),
      bv_utils.build_constant(2, result.exponent.size()+1));

  // NaN?
  result.NaN=prop.lor(
      prop.land(prop.land(unpacked1.infinity, unpacked2.infinity),
                prop.lxor(unpacked1.sign, unpacked2.sign)),
      prop.lor(unpacked1.NaN, unpacked2.NaN));

  // infinity?
  result.infinity=prop.land(
      !result.NaN,
      prop.lor(unpacked1.infinity, unpacked2.infinity));

  // zero?
  // Note that:
  //  1. The zero flag isn't used apart from in divide and
  //     is only set on unpack
  //  2. Subnormals mean that addition or subtraction can't round to 0,
  //     thus we can perform this test now
  //  3. The rules for sign are different for zero
  result.zero=prop.land(
      !prop.lor(result.infinity, result.NaN),
      !prop.lor(result.fraction));


  // sign
  literalt add_sub_sign=
    prop.lxor(prop.lselect(src2_bigger, unpacked2.sign, unpacked1.sign),
              fraction_sign);

  literalt infinity_sign=
    prop.lselect(unpacked1.infinity, unpacked1.sign, unpacked2.sign);

  #if 1
  literalt zero_sign=
    prop.lselect(rounding_mode_bits.round_to_minus_inf,
                 prop.lor(unpacked1.sign, unpacked2.sign),
                 prop.land(unpacked1.sign, unpacked2.sign));

  result.sign=prop.lselect(
    result.infinity,
    infinity_sign,
    prop.lselect(result.zero,
                 zero_sign,
                 add_sub_sign));
  #else
  result.sign=prop.lselect(
    result.infinity,
    infinity_sign,
    add_sub_sign);
  #endif

#if 0
  result.sign=const_literal(false);
  result.fraction.resize(spec.f+1, const_literal(true));
  result.exponent.resize(spec.e, const_literal(false));
  result.NaN=const_literal(false);
  result.infinity=const_literal(false);
  // for(std::size_t i=0; i<result.fraction.size(); i++)
  //  result.fraction[i]=const_literal(true);

  for(std::size_t i=0; i<result.fraction.size(); i++)
    result.fraction[i]=new_fraction2[i];

  return pack(bias(result));
#endif

  return bv_utils.select(result.NaN, NaN, round_and_pack(result));
}

/// Limits the shift distance
bvt float_utilst::limit_distance(
  const bvt &dist,
  mp_integer limit)
{
  std::size_t nb_bits = address_bits(limit);

  bvt upper_bits=dist;
  upper_bits.erase(upper_bits.begin(), upper_bits.begin()+nb_bits);
  literalt or_upper_bits=prop.lor(upper_bits);

  bvt lower_bits=dist;
  lower_bits.resize(nb_bits);

  bvt result;
  result.resize(lower_bits.size());

  // bitwise or with or_upper_bits
  for(std::size_t i=0; i<result.size(); i++)
    result[i]=prop.lor(lower_bits[i], or_upper_bits);

  return result;
}

bvt float_utilst::mul(const bvt &src1, const bvt &src2)
{
  // unpack
  const unbiased_floatt unpacked1=unpack(src1);
  const unbiased_floatt unpacked2=unpack(src2);

  // zero-extend the fractions
  const bvt fraction1=
    bv_utils.zero_extension(unpacked1.fraction, unpacked1.fraction.size()*2);
  const bvt fraction2=
    bv_utils.zero_extension(unpacked2.fraction, unpacked2.fraction.size()*2);

  // multiply fractions
  unbiased_floatt result;
  result.fraction=bv_utils.unsigned_multiplier(fraction1, fraction2);

  // extend exponents to account for overflow
  // add two bits, as we do extra arithmetic on it later
  const bvt exponent1=
    bv_utils.sign_extension(unpacked1.exponent, unpacked1.exponent.size()+2);
  const bvt exponent2=
    bv_utils.sign_extension(unpacked2.exponent, unpacked2.exponent.size()+2);

  bvt added_exponent=bv_utils.add(exponent1, exponent2);

  // adjust, we are thowing in an extra fraction bit
  // it has been extended above
  result.exponent=bv_utils.inc(added_exponent);

  // new sign
  result.sign=prop.lxor(unpacked1.sign, unpacked2.sign);

  // infinity?
  result.infinity=prop.lor(unpacked1.infinity, unpacked2.infinity);

  // NaN?
  {
    bvt NaN_cond;

    NaN_cond.push_back(is_NaN(src1));
    NaN_cond.push_back(is_NaN(src2));

    // infinity * 0 is NaN!
    NaN_cond.push_back(prop.land(unpacked1.zero, unpacked2.infinity));
    NaN_cond.push_back(prop.land(unpacked2.zero, unpacked1.infinity));

    result.NaN=prop.lor(NaN_cond);
  }

  return bv_utils.select(
    result.NaN,
    product_NaN(
      NaN_operand(src1, unpacked1.NaN),
      NaN_operand(src2, unpacked2.NaN),
      result.sign),
    round_and_pack(result));
}

bvt float_utilst::fma(
  const bvt &multiply_lhs,
  const bvt &multiply_rhs,
  const bvt &addend)
{
  // Fused multiply-add: round(src1 * src2 + src3) with a single rounding.
  // The product src1 * src2 is computed exactly (double-width fraction),
  // then src3 is added, and the result is rounded once.

  const unbiased_floatt unpacked_lhs = unpack(multiply_lhs);
  const unbiased_floatt unpacked_rhs = unpack(multiply_rhs);
  const unbiased_floatt unpacked_add = unpack(addend);

  // --- Exact product a*b ---
  const std::size_t frac_size = unpacked_lhs.fraction.size(); // f+1

  bvt prod_fraction = bv_utils.unsigned_multiplier(
    bv_utils.zero_extension(unpacked_lhs.fraction, frac_size * 2),
    bv_utils.zero_extension(unpacked_rhs.fraction, frac_size * 2));
  // Product fraction has width 2*(f+1) bits (double-width fraction w.r.t.
  // inputs).
  // The value is prod_fraction * 2^(prod_exponent - (prod_fraction.size()-1)).
  // Keep full width for exact intermediate result.

  bvt prod_exponent = bv_utils.add(
    bv_utils.sign_extension(
      unpacked_lhs.exponent, unpacked_lhs.exponent.size() + 2),
    bv_utils.sign_extension(
      unpacked_rhs.exponent, unpacked_rhs.exponent.size() + 2));
  prod_exponent = bv_utils.inc(prod_exponent);

  // When either multiplicand is zero, the product fraction is all zeros
  // but prod_exponent is still the sum of the operand exponents, which can
  // be very large.  During alignment the addend would then be treated as
  // the smaller operand and shifted out, losing its bits.  Force
  // prod_exponent to the minimum representable value in that case so the
  // addend always dominates.
  literalt product_is_zero = prop.lor(unpacked_lhs.zero, unpacked_rhs.zero);
  bvt min_exponent = bv_utils.build_constant(
    -(mp_integer(1) << (prod_exponent.size() - 2)), prod_exponent.size());
  prod_exponent = bv_utils.select(product_is_zero, min_exponent, prod_exponent);

  literalt prod_sign = prop.lxor(unpacked_lhs.sign, unpacked_rhs.sign);

  // --- Align c's fraction to the product's wider format ---
  // Product fraction: prod_width bits, binary point after MSB.
  // c fraction: (f+1) bits. Pad on the right to match width, then
  // adjust exponent to compensate.
  const std::size_t prod_width = prod_fraction.size();
  const std::size_t c_pad = prod_width - frac_size;
  bvt c_fraction =
    bv_utils.concatenate(bv_utils.zeros(c_pad), unpacked_add.fraction);
  bvt c_exponent =
    bv_utils.sign_extension(unpacked_add.exponent, prod_exponent.size());

  // --- Add product + c (same logic as add_sub) ---
  bvt exp_diff = bv_utils.sub(prod_exponent, c_exponent);
  literalt c_bigger = exp_diff.back();

  bvt bigger_exp = bv_utils.select(c_bigger, c_exponent, prod_exponent);
  bvt big_frac = bv_utils.select(c_bigger, c_fraction, prod_fraction);
  bvt small_frac = bv_utils.select(c_bigger, prod_fraction, c_fraction);

  bvt distance = bv_utils.absolute_value(exp_diff);
  bvt limited_dist = limit_distance(distance, mp_integer(prod_width + 3));

  bvt big_padded = bv_utils.concatenate(bv_utils.zeros(3), big_frac);
  bvt small_padded = bv_utils.concatenate(bv_utils.zeros(3), small_frac);

  literalt sticky_bit;
  bvt small_shifted =
    sticky_right_shift(small_padded, limited_dist, sticky_bit);
  small_shifted[0] = prop.lor(small_shifted[0], sticky_bit);

  bvt big_ext = bv_utils.zero_extension(big_padded, big_padded.size() + 2);
  bvt small_ext =
    bv_utils.zero_extension(small_shifted, small_shifted.size() + 2);

  literalt subtract_lit = prop.lxor(prod_sign, unpacked_add.sign);
  bvt sum = bv_utils.add_sub(big_ext, small_ext, subtract_lit);

  literalt fraction_sign = sum.back();
  sum = bv_utils.absolute_value(sum);

  unbiased_floatt result;
  result.fraction = sum;
  result.exponent = bv_utils.add(
    bv_utils.sign_extension(bigger_exp, bigger_exp.size() + 1),
    bv_utils.build_constant(2, bigger_exp.size() + 1));

  // Sign
  literalt add_sub_sign = prop.lxor(
    prop.lselect(c_bigger, unpacked_add.sign, prod_sign), fraction_sign);

  // NaN: any input NaN, inf*0, or inf+(-inf) in the addition
  literalt prod_inf = prop.lor(unpacked_lhs.infinity, unpacked_rhs.infinity);
  result.NaN = prop.lor(
    {is_NaN(multiply_lhs),
     is_NaN(multiply_rhs),
     is_NaN(addend),
     prop.land(unpacked_lhs.zero, unpacked_rhs.infinity),
     prop.land(unpacked_rhs.zero, unpacked_lhs.infinity),
     prop.land(
       prop.land(prod_inf, unpacked_add.infinity),
       prop.lxor(prod_sign, unpacked_add.sign))});

  result.infinity =
    prop.land(!result.NaN, prop.lor(prod_inf, unpacked_add.infinity));

  result.zero = prop.land(
    !prop.lor(result.infinity, result.NaN), !prop.lor(result.fraction));

  literalt infinity_sign = prop.lselect(prod_inf, prod_sign, unpacked_add.sign);
  literalt zero_sign = prop.lselect(
    rounding_mode_bits.round_to_minus_inf,
    prop.lor(prod_sign, unpacked_add.sign),
    prop.land(prod_sign, unpacked_add.sign));

  result.sign = prop.lselect(
    result.infinity,
    infinity_sign,
    prop.lselect(result.zero, zero_sign, add_sub_sign));

  // For inf * 0 + NaN, some architectures return the default NaN rather
  // than the NaN addend.
  const NaN_operandt NaN_add = NaN_operand(addend, unpacked_add.NaN);
  const literalt inf_times_zero = prop.lor(
    prop.land(unpacked_lhs.zero, unpacked_rhs.infinity),
    prop.land(unpacked_rhs.zero, unpacked_lhs.infinity));
  literalt is_default_NaN = const_literal(false);
  switch(config.ansi_c.NaN_inf_zero_rule)
  {
  case configt::ansi_ct::NaN_inf_zero_rulet::INPUT_NAN:
    break;
  case configt::ansi_ct::NaN_inf_zero_rulet::DEFAULT_NAN:
    is_default_NaN = inf_times_zero;
    break;
  case configt::ansi_ct::NaN_inf_zero_rulet::DEFAULT_NAN_IF_QUIET:
    is_default_NaN = prop.land(inf_times_zero, !NaN_add.is_signalling_NaN);
    break;
  }

  return bv_utils.select(
    result.NaN,
    NaN_result(
      {NaN_operand(multiply_lhs, unpacked_lhs.NaN),
       NaN_operand(multiply_rhs, unpacked_rhs.NaN),
       NaN_add},
      is_default_NaN),
    round_and_pack(result));
}

std::size_t float_div_exponent_width(const ieee_float_spect &spec)
{
  return std::max(spec.e, address_bits(spec.f)) + 2;
}

bvt float_utilst::div(const bvt &src1, const bvt &src2)
{
  // unpack
  const unbiased_floatt unpacked1=unpack(src1);
  const unbiased_floatt unpacked2=unpack(src2);

  // The quotient needs spec.f + 2 significant bits (the significand plus a
  // guard bit) above the remainder, which provides the sticky bit.  Padding
  // the dividend with spec.f + 2 zeros achieves this for a normal dividend.
  // A subnormal dividend, however, has up to spec.f leading zeros, each of
  // which would cost one significant bit of the quotient. Rather than
  // padding with spec.f more zeros, which makes every division more
  // expensive, normalize the dividend: normalization_shift shifts out all
  // leading zeros of the fraction, keeping its width, and decreases the
  // exponent accordingly, which preserves the value. The divisor need not be
  // normalized, as a subnormal divisor only makes the quotient larger.
  // The exponent of a normalized subnormal can be as small as
  // 1 - bias - spec.f, which needs to remain representable once we have
  // subtracted the exponents and added spec.f below. Hence first extend the
  // exponent to at least the width needed for that exponent arithmetic.
  bvt dividend_fraction = unpacked1.fraction;
  bvt dividend_exponent =
    bv_utils.sign_extension(unpacked1.exponent, float_div_exponent_width(spec));
  normalization_shift(dividend_fraction, dividend_exponent);
  INVARIANT(
    dividend_fraction.size() == unpacked1.fraction.size(),
    "normalization_shift keeps the width of the fraction");

  std::size_t div_width = dividend_fraction.size() * 2 + 1;

  // pad fraction1 with zeros
  bvt fraction1 = dividend_fraction;
  fraction1.reserve(div_width);
  while(fraction1.size()<div_width)
    fraction1.insert(fraction1.begin(), const_literal(false));

  // zero-extend fraction2
  const bvt fraction2=
    bv_utils.zero_extension(unpacked2.fraction, div_width);

  // divide fractions
  unbiased_floatt result;
  bvt rem;
  bv_utils.unsigned_divider(fraction1, fraction2, result.fraction, rem);

  // is there a remainder?
  literalt have_remainder=bv_utils.is_not_zero(rem);

  // we throw this into the result, as one additional bit,
  // to get the right rounding decision
  result.fraction.insert(
    result.fraction.begin(), have_remainder);

  // We will subtract the exponents and then add spec.f, see
  // float_div_exponent_width; normalization_shift has extended the exponent
  // of the dividend to at least that width.
  const std::size_t exponent_width = dividend_exponent.size();
  const bvt &exponent1 = dividend_exponent;
  const bvt exponent2 =
    bv_utils.sign_extension(unpacked2.exponent, exponent_width);

  // subtract exponents
  bvt added_exponent=bv_utils.sub(exponent1, exponent2);

  // adjust, as we have thown in extra fraction bits
  result.exponent=bv_utils.add(
    added_exponent,
    bv_utils.build_constant(spec.f, added_exponent.size()));

  // new sign
  result.sign=prop.lxor(unpacked1.sign, unpacked2.sign);

  // Infinity? This happens when
  // 1) dividing a non-nan/non-zero by zero, or
  // 2) first operand is inf and second is non-nan and non-zero
  // In particular, inf/0=inf.
  result.infinity=
    prop.lor(
      prop.land(!unpacked1.zero,
      prop.land(!unpacked1.NaN,
                unpacked2.zero)),
      prop.land(unpacked1.infinity,
      prop.land(!unpacked2.NaN,
                !unpacked2.zero)));

  // NaN?
  result.NaN=prop.lor(unpacked1.NaN,
             prop.lor(unpacked2.NaN,
             prop.lor(prop.land(unpacked1.zero, unpacked2.zero),
                      prop.land(unpacked1.infinity, unpacked2.infinity))));

  // Division by infinity produces zero, unless we have NaN
  literalt force_zero=
    prop.land(!unpacked1.NaN, unpacked2.infinity);

  result.fraction=bv_utils.select(force_zero,
    bv_utils.zeros(result.fraction.size()), result.fraction);

  return bv_utils.select(
    result.NaN,
    product_NaN(
      NaN_operand(src1, unpacked1.NaN),
      NaN_operand(src2, unpacked2.NaN),
      result.sign),
    round_and_pack(result));
}

bvt float_utilst::rem(const bvt &src1, const bvt &src2)
{
  /* The semantics of floating-point remainder implemented as below
     is the sensible one.  Unfortunately this is not the one required
     by IEEE-754 or fmod / remainder.  Martin has discussed the
     'correct' semantics with Christoph and Alberto at length as
     well as talking to various hardware designers and we still
     hasn't found a good way to implement them in a solver.
     We have some approaches that are correct but they really
     don't scale. */

  const unbiased_floatt unpacked1 = unpack(src1);
  const unbiased_floatt unpacked2 = unpack(src2);

  // stub: do (src2.infinity ? src1 : (src1/src2)*src2))
  bvt result = bv_utils.select(
    unpacked2.infinity, src1, sub(src1, mul(div(src1, src2), src2)));

  // A NaN result is the one that the configuration chooses for the
  // operands src1 and src2, which neither returning src1 nor the
  // composition of the operations above need give.
  return bv_utils.select(
    is_NaN(result),
    NaN_result(
      {NaN_operand(src1, unpacked1.NaN), NaN_operand(src2, unpacked2.NaN)}),
    result);
}

bvt float_utilst::negate(const bvt &src)
{
  PRECONDITION(!src.empty());
  bvt result=src;
  literalt &sign_bit=result[result.size()-1];
  sign_bit=!sign_bit;
  return result;
}

bvt float_utilst::abs(const bvt &src)
{
  PRECONDITION(!src.empty());
  bvt result=src;
  result[result.size()-1]=const_literal(false);
  return result;
}

literalt float_utilst::relation(
  const bvt &src1,
  relt rel,
  const bvt &src2)
{
  if(rel==relt::GT)
    return relation(src2, relt::LT, src1); // swapped
  else if(rel==relt::GE)
    return relation(src2, relt::LE, src1); // swapped

  PRECONDITION(rel == relt::EQ || rel == relt::LT || rel == relt::LE);

  // special cases: -0 and 0 are equal
  literalt is_zero1=is_zero(src1);
  literalt is_zero2=is_zero(src2);
  literalt both_zero=prop.land(is_zero1, is_zero2);

  // NaN compares to nothing
  literalt is_NaN1=is_NaN(src1);
  literalt is_NaN2=is_NaN(src2);
  literalt NaN=prop.lor(is_NaN1, is_NaN2);

  if(rel==relt::LT || rel==relt::LE)
  {
    literalt bitwise_equal=bv_utils.equal(src1, src2);

    // signs different? trivial! Unless Zero.

    literalt signs_different=
      prop.lxor(sign_bit(src1), sign_bit(src2));

    // as long as the signs match: compare like unsigned numbers

    // this works due to the BIAS
    literalt less_than1=bv_utils.unsigned_less_than(src1, src2);

    // if both are negative (and not the same), need to turn around!
    literalt less_than2=
        prop.lxor(less_than1, prop.land(sign_bit(src1), sign_bit(src2)));

    literalt less_than3=
      prop.lselect(signs_different,
        sign_bit(src1),
        less_than2);

    if(rel==relt::LT)
    {
      bvt and_bv;
      and_bv.push_back(less_than3);
      and_bv.push_back(!bitwise_equal); // for the case of two negative numbers
      and_bv.push_back(!both_zero);
      and_bv.push_back(!NaN);

      return prop.land(and_bv);
    }
    else if(rel==relt::LE)
    {
      bvt or_bv;
      or_bv.push_back(less_than3);
      or_bv.push_back(both_zero);
      or_bv.push_back(bitwise_equal);

      return prop.land(prop.lor(or_bv), !NaN);
    }
    else
      UNREACHABLE;
  }
  else if(rel==relt::EQ)
  {
    literalt bitwise_equal=bv_utils.equal(src1, src2);

    return prop.land(
      prop.lor(bitwise_equal, both_zero),
      !NaN);
  }

  // not reached
  UNREACHABLE;
  return const_literal(false);
}

literalt float_utilst::is_zero(const bvt &src)
{
  PRECONDITION(!src.empty());
  bvt all_but_sign;
  all_but_sign=src;
  all_but_sign.resize(all_but_sign.size()-1);
  return bv_utils.is_zero(all_but_sign);
}

literalt float_utilst::is_plus_inf(const bvt &src)
{
  bvt and_bv;
  and_bv.push_back(!sign_bit(src));
  and_bv.push_back(exponent_all_ones(src));
  and_bv.push_back(fraction_all_zeros(src));
  return prop.land(and_bv);
}

literalt float_utilst::is_infinity(const bvt &src)
{
  return prop.land(
    exponent_all_ones(src),
    fraction_all_zeros(src));
}

/// Gets the unbiased exponent in a floating-point bit-vector
bvt float_utilst::get_exponent(const bvt &src)
{
  return bv_utils.extract(src, spec.f, spec.f+spec.e-1);
}

/// Gets the fraction without hidden bit in a floating-point bit-vector src
bvt float_utilst::get_fraction(const bvt &src)
{
  return bv_utils.extract(src, 0, spec.f-1);
}

literalt float_utilst::is_minus_inf(const bvt &src)
{
  bvt and_bv;
  and_bv.push_back(sign_bit(src));
  and_bv.push_back(exponent_all_ones(src));
  and_bv.push_back(fraction_all_zeros(src));
  return prop.land(and_bv);
}

literalt float_utilst::is_NaN(const bvt &src)
{
  return prop.land(exponent_all_ones(src),
                   !fraction_all_zeros(src));
}

literalt float_utilst::exponent_all_ones(const bvt &src)
{
  bvt exponent=src;

  // removes the fractional part
  exponent.erase(exponent.begin(), exponent.begin()+spec.f);

  // removes the sign
  exponent.resize(spec.e);

  return bv_utils.is_all_ones(exponent);
}

literalt float_utilst::exponent_all_zeros(const bvt &src)
{
  bvt exponent=src;

  // removes the fractional part
  exponent.erase(exponent.begin(), exponent.begin()+spec.f);

  // removes the sign
  exponent.resize(spec.e);

  return bv_utils.is_zero(exponent);
}

literalt float_utilst::fraction_all_zeros(const bvt &src)
{
  PRECONDITION(src.size() == spec.width());
  // does not include hidden bit
  bvt tmp=src;
  tmp.resize(spec.f);
  return bv_utils.is_zero(tmp);
}

/// normalize fraction/exponent pair returns 'zero' if fraction is zero
void float_utilst::normalization_shift(bvt &fraction, bvt &exponent)
{
  #if 0
  // this thing is quadratic!

  bvt new_fraction=prop.new_variables(fraction.size());
  bvt new_exponent=prop.new_variables(exponent.size());

  // i is the shift distance
  for(std::size_t i=0; i<fraction.size(); i++)
  {
    bvt equal;

    // the bits above need to be zero
    for(std::size_t j=0; j<i; j++)
      equal.push_back(
        !fraction[fraction.size()-1-j]);

    // this one needs to be one
    equal.push_back(fraction[fraction.size()-1-i]);

    // iff all of that holds, we shift here!
    literalt shift=prop.land(equal);

    // build shifted value
    bvt shifted_fraction=bv_utils.shift(fraction, bv_utilst::shiftt::SHIFT_LEFT, i);
    bv_utils.cond_implies_equal(shift, shifted_fraction, new_fraction);

    // build new exponent
    bvt adjustment=bv_utils.build_constant(-i, exponent.size());
    bvt added_exponent=bv_utils.add(exponent, adjustment);
    bv_utils.cond_implies_equal(shift, added_exponent, new_exponent);
  }

  // Fraction all zero? It stays zero.
  // The exponent is undefined in that case.
  literalt fraction_all_zero=bv_utils.is_zero(fraction);
  bvt zero_fraction;
  zero_fraction.resize(fraction.size(), const_literal(false));
  bv_utils.cond_implies_equal(fraction_all_zero, zero_fraction, new_fraction);

  fraction=new_fraction;
  exponent=new_exponent;

  #else

  // n-log-n alignment shifter.
  // The worst-case shift is the number of fraction
  // bits minus one, in case the fraction is one exactly.
  PRECONDITION(!fraction.empty());
  // Shifting by up to fraction.size() - 1 needs address_bits(fraction.size())
  // stages.
  std::size_t depth = address_bits(fraction.size());

  // sign-extend to ensure the arithmetic below cannot result in overflow/underflow
  exponent =
    bv_utils.sign_extension(exponent, std::max(depth, exponent.size() + 1));

  bvt exponent_delta=bv_utils.zeros(exponent.size());

  // Fraction smaller than the max distance? Pad up with zeros.
  std::size_t max_distance = 1 << (depth - 1);

  if(fraction.size() < max_distance)
    fraction = bv_utils.zero_extension(fraction, max_distance);

  for(int d=depth-1; d>=0; d--)
  {
    std::size_t distance=(1<<d);

    INVARIANT(
      fraction.size() >= distance, "fraction must be larger or equal distance");

    // check if first 'distance'-many bits are zeros
    const bvt prefix=bv_utils.extract_msb(fraction, distance);
    literalt prefix_is_zero=bv_utils.is_zero(prefix);

    // If so, shift the zeros out left by 'distance'.
    // Otherwise, leave as is.
    const bvt shifted=
      bv_utils.shift(fraction, bv_utilst::shiftt::SHIFT_LEFT, distance);

    fraction=
      bv_utils.select(prefix_is_zero, shifted, fraction);

    // add corresponding weight to exponent
    INVARIANT(
      d < (signed)exponent_delta.size(),
      "depth must be smaller than exponent size");
    exponent_delta[d]=prefix_is_zero;
  }

  exponent=bv_utils.sub(exponent, exponent_delta);

  #endif
}

/// make sure exponent is not too small; the exponent is unbiased
void float_utilst::denormalization_shift(bvt &fraction, bvt &exponent)
{
  PRECONDITION(exponent.size() >= spec.e);

  mp_integer bias=spec.bias();

  // Is the exponent strictly less than -bias+1, i.e., exponent<-bias+1?
  // This is transformed to distance=(-bias+1)-exponent
  // i.e., distance>0
  // Note that 1-bias is the exponent represented by 0...01,
  // i.e. the exponent of the smallest normal number and thus the 'base'
  // exponent for subnormal numbers.

#if 1
  // Need to sign extend to avoid overflow.  Note that this is a
  // relatively rare problem as the value needs to be close to the top
  // of the exponent range and then range must not have been
  // previously extended as add, multiply, etc. do.  This is primarily
  // to handle casting down from larger ranges.
  exponent=bv_utils.sign_extension(exponent, exponent.size() + 1);
#endif

  bvt distance=bv_utils.sub(
    bv_utils.build_constant(-bias+1, exponent.size()), exponent);

  // use sign bit
  literalt denormal=prop.land(
    !distance.back(),
    !bv_utils.is_zero(distance));

#if 1
  // Care must be taken to not loose information required for the
  // guard and sticky bits.  +3 is for the hidden, guard and sticky bits.
  if(fraction.size() < (spec.f + 3))
  {
    // Add zeros at the LSB end for the guard bit to shift into
    fraction=
      bv_utils.concatenate(bv_utils.zeros((spec.f + 3) - fraction.size()),
                           fraction);
  }

  bvt denormalisedFraction=fraction;

  literalt sticky_bit=const_literal(false);
  denormalisedFraction =
    sticky_right_shift(fraction, distance, sticky_bit);
  denormalisedFraction[0]=prop.lor(denormalisedFraction[0], sticky_bit);

  fraction=
    bv_utils.select(
      denormal,
      denormalisedFraction,
      fraction);

#else
  fraction=
    bv_utils.select(
      denormal,
      bv_utils.shift(fraction, bv_utilst::LRIGHT, distance),
      fraction);
#endif

  exponent=
    bv_utils.select(denormal,
      bv_utils.build_constant(-bias, exponent.size()),
      exponent);
}

float_utilst::unbiased_floatt float_utilst::rounder(const unbiased_floatt &src)
{
  // incoming: some fraction (with explicit 1),
  //           some exponent without bias
  // outgoing: rounded, with right size, but still unpacked

  bvt aligned_fraction=src.fraction,
      aligned_exponent=src.exponent;

  {
    std::size_t exponent_bits = std::max(address_bits(spec.f), spec.e) + 1;

    // before normalization, make sure exponent is large enough
    if(aligned_exponent.size()<exponent_bits)
    {
      // sign extend
      aligned_exponent=
        bv_utils.sign_extension(aligned_exponent, exponent_bits);
    }
  }

  // align it!
  normalization_shift(aligned_fraction, aligned_exponent);
  denormalization_shift(aligned_fraction, aligned_exponent);

  unbiased_floatt result;
  result.fraction=aligned_fraction;
  result.exponent=aligned_exponent;
  result.sign=src.sign;
  result.NaN=src.NaN;
  result.infinity=src.infinity;

  round_fraction(result);
  round_exponent(result);

  return result;
}

bvt float_utilst::round_and_pack(const unbiased_floatt &src)
{
  return pack(bias(rounder(src)));
}

/// rounding decision for fraction using sticky bit
literalt float_utilst::fraction_rounding_decision(
  const std::size_t dest_bits,
  const literalt sign,
  const bvt &fraction)
{
  PRECONDITION(dest_bits < fraction.size());

  // we have too many fraction bits
  std::size_t extra_bits=fraction.size()-dest_bits;

  // more than two extra bits are superflus, and are
  // turned into a sticky bit

  literalt sticky_bit=const_literal(false);

  if(extra_bits>=2)
  {
    // We keep most-significant bits, and thus the tail is made
    // of least-significant bits.
    bvt tail=bv_utils.extract(fraction, 0, extra_bits-2);
    sticky_bit=prop.lor(tail);
  }

  // the rounding bit is the last extra bit
  INVARIANT(
    extra_bits >= 1, "the extra bits include at least the rounding bit");
  literalt rounding_bit=fraction[extra_bits-1];

  // we get one bit of the fraction for some rounding decisions
  literalt rounding_least=fraction[extra_bits];

  // round-to-nearest (ties to even)
  literalt round_to_even=
    prop.land(rounding_bit,
              prop.lor(rounding_least, sticky_bit));

  // round up
  literalt round_to_plus_inf=
    prop.land(!sign,
              prop.lor(rounding_bit, sticky_bit));

  // round down
  literalt round_to_minus_inf=
    prop.land(sign,
              prop.lor(rounding_bit, sticky_bit));

  // round to zero
  literalt round_to_zero=
    const_literal(false);

  // round-to-nearest (ties to away)
  literalt round_to_away = rounding_bit;

  // now select appropriate one
  // clang-format off
  return prop.lselect(rounding_mode_bits.round_to_even, round_to_even,
         prop.lselect(rounding_mode_bits.round_to_plus_inf, round_to_plus_inf,
         prop.lselect(rounding_mode_bits.round_to_minus_inf, round_to_minus_inf,
         prop.lselect(rounding_mode_bits.round_to_zero, round_to_zero,
         prop.lselect(rounding_mode_bits.round_to_away, round_to_away,
           prop.new_variable()))))); // otherwise non-det
  // clang-format on
}

void float_utilst::round_fraction(unbiased_floatt &result)
{
  std::size_t fraction_size=spec.f+1;

  // do we need to enlarge the fraction?
  if(result.fraction.size()<fraction_size)
  {
    // pad with zeros at bottom
    std::size_t padding=fraction_size-result.fraction.size();

    result.fraction=bv_utils.concatenate(
      bv_utils.zeros(padding),
      result.fraction);

    INVARIANT(
      result.fraction.size() == fraction_size,
      "sizes should be equal as result.fraction was zero-padded");
  }
  else if(result.fraction.size()==fraction_size) // it stays
  {
    // do nothing
  }
  else // fraction gets smaller -- rounding
  {
    std::size_t extra_bits=result.fraction.size()-fraction_size;
    INVARIANT(
      extra_bits >= 1,
      "the extra bits should at least include the rounding bit");

    // this computes the rounding decision
    literalt increment=fraction_rounding_decision(
      fraction_size, result.sign, result.fraction);

    // chop off all the extra bits
    result.fraction=bv_utils.extract(
      result.fraction, extra_bits, result.fraction.size()-1);

    INVARIANT(
      result.fraction.size() == fraction_size,
      "sizes should be equal as extra bits were chopped off from "
      "result.fraction");

#if 0
    // *** does not catch when the overflow goes subnormal -> normal ***
    // incrementing the fraction might result in an overflow
    result.fraction=
      bv_utils.zero_extension(result.fraction, result.fraction.size()+1);

    result.fraction=bv_utils.incrementer(result.fraction, increment);

    literalt overflow=result.fraction.back();

    // In case of an overflow, the exponent has to be incremented.
    // "Post normalization" is then required.
    result.exponent=
      bv_utils.incrementer(result.exponent, overflow);

    // post normalization of the fraction
    literalt integer_part1=result.fraction.back();
    literalt integer_part0=result.fraction[result.fraction.size()-2];
    literalt new_integer_part=prop.lor(integer_part1, integer_part0);

    result.fraction.resize(result.fraction.size()-1);
    result.fraction.back()=new_integer_part;

#else
    // When incrementing due to rounding there are two edge
    // cases we need to be aware of:
    //  1. If the number is normal, the increment can overflow.
    //     In this case we need to increment the exponent and
    //     set the MSB of the fraction to 1.
    //  2. If the number is the largest subnormal, the increment
    //     can change the MSB making it normal.  Thus the exponent
    //     must be incremented but the fraction will be OK.
    literalt oldMSB=result.fraction.back();

    result.fraction=bv_utils.incrementer(result.fraction, increment);

    // Normal overflow when old MSB == 1 and new MSB == 0
    literalt overflow=prop.land(oldMSB, neg(result.fraction.back()));

    // Subnormal to normal transition when old MSB == 0 and new MSB == 1
    literalt subnormal_to_normal=
      prop.land(neg(oldMSB), result.fraction.back());

    // In case of an overflow or subnormal to normal conversion,
    // the exponent has to be incremented.
    result.exponent=
      bv_utils.incrementer(result.exponent,
                           prop.lor(overflow, subnormal_to_normal));

    // post normalization of the fraction
    // In the case of overflow, set the MSB to 1
    // The subnormal case will have (only) the MSB set to 1
    result.fraction.back()=prop.lor(result.fraction.back(), overflow);
#endif
  }
}

void float_utilst::round_exponent(unbiased_floatt &result)
{
  PRECONDITION(result.exponent.size() >= spec.e);

  // do we need to enlarge the exponent?
  if(result.exponent.size() == spec.e) // it stays
  {
    // do nothing
  }
  else // exponent gets smaller -- chop off top bits
  {
    bvt old_exponent=result.exponent;
    result.exponent.resize(spec.e);

    // max_exponent is the maximum representable
    // i.e. 1 higher than the maximum possible for a normal number
    bvt max_exponent=
      bv_utils.build_constant(
        spec.max_exponent()-spec.bias(), old_exponent.size());

    // the exponent is garbage if the fractional is zero

    literalt exponent_too_large=
      prop.land(
        !bv_utils.signed_less_than(old_exponent, max_exponent),
        !bv_utils.is_zero(result.fraction));

#if 1
    // Directed rounding modes round overflow to the maximum normal
    // depending on the particular mode and the sign
    literalt overflow_to_inf=
      prop.lor(rounding_mode_bits.round_to_even,
      prop.lor(prop.land(rounding_mode_bits.round_to_plus_inf,
                         !result.sign),
               prop.land(rounding_mode_bits.round_to_minus_inf,
                         result.sign)));

    literalt set_to_max=
      prop.land(exponent_too_large, !overflow_to_inf);


    bvt largest_normal_exponent=
      bv_utils.build_constant(
        spec.max_exponent()-(spec.bias() + 1), result.exponent.size());

    result.exponent=
      bv_utils.select(set_to_max, largest_normal_exponent, result.exponent);

    result.fraction=
      bv_utils.select(set_to_max,
                      bv_utils.inverted(bv_utils.zeros(result.fraction.size())),
                      result.fraction);

    result.infinity=prop.lor(result.infinity,
                             prop.land(exponent_too_large,
                                       overflow_to_inf));
#else
    result.infinity=prop.lor(result.infinity, exponent_too_large);
#endif
  }
}

/// takes an unbiased float, and applies the bias
float_utilst::biased_floatt float_utilst::bias(const unbiased_floatt &src)
{
  PRECONDITION(src.fraction.size() == spec.f + 1);

  biased_floatt result;

  result.sign=src.sign;
  result.NaN=src.NaN;
  result.infinity=src.infinity;

  // we need to bias the new exponent
  result.exponent=add_bias(src.exponent);

  // strip off hidden bit

  literalt hidden_bit=src.fraction[src.fraction.size()-1];
  literalt denormal=!hidden_bit;

  result.fraction=src.fraction;
  result.fraction.resize(spec.f);

  // make exponent zero if its denormal
  // (includes zero)
  for(std::size_t i=0; i<result.exponent.size(); i++)
    result.exponent[i]=
      prop.land(result.exponent[i], !denormal);

  return result;
}

bvt float_utilst::add_bias(const bvt &src)
{
  PRECONDITION(src.size() == spec.e);

  return bv_utils.add(
    src,
    bv_utils.build_constant(spec.bias(), spec.e));
}

bvt float_utilst::sub_bias(const bvt &src)
{
  PRECONDITION(src.size() == spec.e);

  return bv_utils.sub(
    src,
    bv_utils.build_constant(spec.bias(), spec.e));
}

float_utilst::unbiased_floatt float_utilst::unpack(const bvt &src)
{
  PRECONDITION(src.size() == spec.width());

  unbiased_floatt result;

  result.sign=sign_bit(src);

  result.fraction=get_fraction(src);
  result.fraction.push_back(is_normal(src)); // add hidden bit

  result.exponent=get_exponent(src);
  CHECK_RETURN(result.exponent.size() == spec.e);

  // unbias the exponent
  literalt denormal=bv_utils.is_zero(result.exponent);

  result.exponent=
    bv_utils.select(denormal,
      bv_utils.build_constant(-spec.bias()+1, spec.e),
      sub_bias(result.exponent));

  result.infinity=is_infinity(src);
  result.zero=is_zero(src);
  result.NaN=is_NaN(src);

  return result;
}

bvt float_utilst::pack(const biased_floatt &src)
{
  PRECONDITION(src.fraction.size() == spec.f);
  PRECONDITION(src.exponent.size() == spec.e);

  bvt result;
  result.resize(spec.width());

  // do sign; the operations that may return a NaN return NaN_result for
  // it rather than the NaN that this function returns
  result[result.size() - 1] = src.sign;

  literalt infinity_or_NaN=
    prop.lor(src.NaN, src.infinity);

  // just copy fraction
  for(std::size_t i=0; i<spec.f; i++)
    result[i]=prop.land(src.fraction[i], !infinity_or_NaN);

  // a NaN: set the most significant fraction bit
  result[spec.f - 1] = prop.lor(result[spec.f - 1], src.NaN);

  // do exponent
  for(std::size_t i=0; i<spec.e; i++)
    result[i+spec.f]=prop.lor(
      src.exponent[i],
      infinity_or_NaN);

  return result;
}

ieee_float_valuet float_utilst::get(const bvt &src) const
{
  mp_integer int_value=0;

  for(std::size_t i=0; i<src.size(); i++)
    int_value+=power(2, i)*prop.l_get(src[i]).is_true();

  ieee_float_valuet result;
  result.spec=spec;
  result.unpack(int_value);

  return result;
}

bvt float_utilst::sticky_right_shift(
  const bvt &op,
  const bvt &dist,
  literalt &sticky)
{
  std::size_t d=1;
  bvt result=op;
  sticky=const_literal(false);

  for(std::size_t stage=0; stage<dist.size(); stage++)
  {
    if(dist[stage]!=const_literal(false))
    {
      bvt tmp=bv_utils.shift(result, bv_utilst::shiftt::SHIFT_LRIGHT, d);

      bvt lost_bits;

      if(d<=result.size())
        lost_bits=bv_utils.extract(result, 0, d-1);
      else
        lost_bits=result;

      sticky=prop.lor(
          prop.land(dist[stage], prop.lor(lost_bits)),
          sticky);

      result=bv_utils.select(dist[stage], tmp, result);
    }

    d=d<<1;
  }

  return result;
}

bvt float_utilst::debug1(
  const bvt &src1,
  const bvt &)
{
  return src1;
}

bvt float_utilst::debug2(
  const bvt &op0,
  const bvt &)
{
  return op0;
}
