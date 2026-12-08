/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "boolbv.h"

#include <algorithm>

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/cprover_prefix.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>

std::optional<mp_integer>
boolbvt::try_get_constant_index(const exprt &index, const bvt &index_bv) const
{
  const irep_idt &type_id = index.type().id();
  if((type_id != ID_unsignedbv && type_id != ID_signedbv) || index_bv.empty())
    return std::nullopt;

  mp_integer result = 0;
  for(std::size_t bit = index_bv.size(); bit > 0; --bit)
  {
    const literalt l = index_bv[bit - 1];
    if(!l.is_constant())
      return std::nullopt;
    result = result * 2;
    if(l.is_true())
      result += 1;
  }

  if(type_id == ID_signedbv && index_bv.back().is_true())
    result -= power(2, index_bv.size());

  return result;
}

void boolbvt::for_each_matching_array_index(
  const exprt &index,
  const bvt &index_bv,
  const mp_integer &array_size,
  const std::function<void(const mp_integer &, literalt)> &fn)
{
  if(array_size <= 0)
    return;

  const irep_idt &type_id = index.type().id();
  const mp_integer max_fast_size = power(2, 62);
  if(
    (type_id == ID_unsignedbv || type_id == ID_signedbv) && !index_bv.empty() &&
    array_size <= max_fast_size)
  {
    const std::uint64_t size_u64 = numeric_cast_v<std::uint64_t>(array_size);
    const bool is_signed = type_id == ID_signedbv;
    // A statically negative signed index can never match any i >= 0.
    if(is_signed && index_bv.back().is_constant() && index_bv.back().is_true())
      return;

    const std::size_t nonneg_bits =
      is_signed ? (index_bv.size() - 1) : index_bv.size();

    // Any statically true bit at position >= 62 forces the index >= 2^62 >=
    // array_size.
    for(std::size_t b = 62; b < nonneg_bits; ++b)
    {
      if(index_bv[b].is_constant() && index_bv[b].is_true())
        return;
    }

    // Lock all bits outside [0, min(nonneg_bits, 62)) to 0 and lock every
    // constant bit inside that range to its constant value.
    std::uint64_t const_mask = ~std::uint64_t{0};
    std::uint64_t const_val = 0;
    const std::size_t active_bits = std::min<std::size_t>(nonneg_bits, 62);
    for(std::size_t b = 0; b < active_bits; ++b)
    {
      if(index_bv[b].is_constant())
      {
        if(index_bv[b].is_true())
          const_val |= (std::uint64_t{1} << b);
      }
      else
      {
        const_mask &= ~(std::uint64_t{1} << b);
      }
    }

    std::uint64_t v = const_val;
    while(v < size_u64)
    {
      const literalt eq_lit =
        bv_utils.equal(index_bv, bv_utils.build_constant(v, index_bv.size()));
      if(!eq_lit.is_false())
        fn(mp_integer(v), eq_lit);

      if((v | const_mask) == UINT64_MAX)
        break;
      v = (((v | const_mask) + 1) & ~const_mask) | const_val;
    }
    return;
  }

  for(mp_integer i = 0; i < array_size; i = i + 1)
  {
    const literalt eq_lit =
      convert(equal_exprt(index, from_integer(i, index.type())));
    if(!eq_lit.is_false())
      fn(i, eq_lit);
  }
}

bvt boolbvt::convert_index(const index_exprt &expr)
{
  const exprt &array=expr.array();
  const exprt &index=expr.index();

  const typet &array_op_type = array.type();

  bvt bv;

  if(array_op_type.id()==ID_array)
  {
    const array_typet &array_type=
      to_array_type(array_op_type);

    // see if the array size is constant

    if(is_unbounded_array(array_type))
    {
      // use array decision procedure

      if(has_byte_operator(expr))
      {
        const index_exprt final_expr =
          to_index_expr(lower_byte_operators(expr, ns));
        CHECK_RETURN(final_expr != expr);
        bv = convert_bv(final_expr);

        // record type if array is a symbol
        const exprt &final_array = final_expr.array();
        if(
          final_array.id() == ID_symbol || final_array.id() == ID_nondet_symbol)
        {
          const auto &array_width_opt = bv_width.get_width_opt(array_type);
          (void)map.get_literals(
            final_array.get(ID_identifier),
            array_type,
            array_width_opt.value_or(0));
        }

        // make sure we have the index in the cache
        convert_bv(final_expr.index());
      }
      else
      {
        // free variables
        bv = prop.new_variables(boolbv_width(expr.type()));

        record_array_index(expr);

        // record type if array is a symbol
        if(array.id() == ID_symbol || array.id() == ID_nondet_symbol)
        {
          const auto &array_width_opt = bv_width.get_width_opt(array_type);
          (void)map.get_literals(
            array.get(ID_identifier), array_type, array_width_opt.value_or(0));
        }

        // make sure we have the index in the cache
        convert_bv(index);
      }

      return bv;
    }

    // Must have a finite size
    mp_integer array_size =
      numeric_cast_v<mp_integer>(to_constant_expr(array_type.size()));

    bvt index_bv;
    {
      // see if the index address is constant
      // many of these are compacted by simplify_expr
      // but variable location writes or pointer_object expressions can block
      // syntactic constant folding even when the flattened index is constant
      auto maybe_index_value = numeric_cast<mp_integer>(index);
      if(!maybe_index_value.has_value())
      {
        index_bv = convert_bv(index);
        maybe_index_value = try_get_constant_index(index, index_bv);
      }
      if(maybe_index_value.has_value())
      {
        return convert_index(array, maybe_index_value.value());
      }
    }

    // Special case : arrays of one thing (useful for constants)
    // TODO : merge with ACTUAL_ARRAY_HACK so that ranges of the same
    // value, bit-patterns with the same value, etc. are treated like
    // this rather than as a series of individual options.
    #define UNIFORM_ARRAY_HACK
    #ifdef UNIFORM_ARRAY_HACK
    bool is_uniform = array.id() == ID_array_of;

    if(array.is_constant() || array.id() == ID_array)
    {
      is_uniform = array.operands().size() <= 1 ||
                   std::all_of(
                     ++array.operands().begin(),
                     array.operands().end(),
                     [&array](const exprt &expr) {
                       return expr == to_multi_ary_expr(array).op0();
                     });
    }

    if(is_uniform && prop.has_set_to())
    {
      static int uniform_array_counter;  // Temporary hack

      const std::string identifier = CPROVER_PREFIX "internal_uniform_array_" +
                                     std::to_string(uniform_array_counter++);

      symbol_exprt result(identifier, expr.type());
      bv = convert_bv(result);

      // return an unconstrained value in case of an empty array (the access is
      // necessarily out-of-bounds)
      if(!array.has_operands())
        return bv;

      equal_exprt value_equality(result, to_multi_ary_expr(array).op0());

      binary_relation_exprt lower_bound(
        from_integer(0, index.type()), ID_le, index);
      binary_relation_exprt upper_bound(
        index, ID_lt, from_integer(array_size, index.type()));

      and_exprt range_condition(std::move(lower_bound), std::move(upper_bound));
      implies_exprt implication(
        std::move(range_condition), std::move(value_equality));

      // Simplify may remove the lower bound if the type
      // is correct.
      prop.l_set_to_true(convert(simplify_expr(implication, ns)));

      return bv;
    }
    #endif

    #define ACTUAL_ARRAY_HACK
    #ifdef ACTUAL_ARRAY_HACK
    // More useful when updates to concrete locations in
    // actual arrays are compacted by simplify_expr
    if((array.is_constant() || array.id() == ID_array) && prop.has_set_to())
    {
      #ifdef CONSTANT_ARRAY_HACK
      // TODO : Compile the whole array into a single relation
      #endif

      // Symbol for output
      static int actual_array_counter;  // Temporary hack

      const std::string identifier = CPROVER_PREFIX "internal_actual_array_" +
                                     std::to_string(actual_array_counter++);

      symbol_exprt result(identifier, expr.type());
      bv = convert_bv(result);

      // add implications

#ifdef COMPACT_EQUAL_CONST
      bv_utils.equal_const_register(convert_bv(index));  // Definitely
      bv_utils.equal_const_register(convert_bv(result)); // Maybe
#endif

      const auto &operands = array.operands();
      INVARIANT(
        mp_integer(operands.size()) == array_size,
        "this loop iterates over the array, so `operands.size()` should match "
        "`array_size`");

      for_each_matching_array_index(
        index,
        index_bv,
        array_size,
        [&](const mp_integer &i, literalt eq_lit)
        {
          prop.l_set_to_true(prop.limplies(
            eq_lit,
            convert(
              equal_exprt(result, operands[numeric_cast_v<std::size_t>(i)]))));
        });

      return bv;
    }

#endif


    // TODO : As with constant index, there is a trade-off
    // of when it is best to flatten the whole array and
    // when it is best to use the array theory and then use
    // one or more of the above encoding strategies.

    // get literals for the whole array
    const std::size_t width = boolbv_width(expr.type());

    const bvt &array_bv =
      convert_bv(array, numeric_cast_v<std::size_t>(array_size * width));

    // TODO: maybe a shifter-like construction would be better
    // Would be a lot more compact but propagate worse

    if(prop.has_set_to())
    {
      // free variables
      bv = prop.new_variables(width);

      // add implications

#ifdef COMPACT_EQUAL_CONST
      bv_utils.equal_const_register(index_bv); // Definitely
#endif

      bvt equal_bv;
      equal_bv.resize(width);

      for_each_matching_array_index(
        index,
        index_bv,
        array_size,
        [&](const mp_integer &i, literalt eq_lit)
        {
          const std::size_t offset = numeric_cast_v<std::size_t>(i * width);

          for(std::size_t j = 0; j < width; j++)
            equal_bv[j] = prop.lequal(bv[j], array_bv[offset + j]);

          prop.l_set_to_true(prop.limplies(eq_lit, prop.land(equal_bv)));
        });
    }
    else
    {
      bv.resize(width);

#ifdef COMPACT_EQUAL_CONST
      bv_utils.equal_const_register(index_bv); // Definitely
#endif

      DATA_INVARIANT(
        array_size > 0,
        "non-positive array sizes are forbidden in goto programs");

      bool first = true;
      for_each_matching_array_index(
        index,
        index_bv,
        array_size,
        [&](const mp_integer &i, literalt e)
        {
          const std::size_t offset = numeric_cast_v<std::size_t>(i * width);

          for(std::size_t j = 0; j < width; j++)
          {
            literalt l = array_bv[offset + j];

            if(first) // this initializes bv
              bv[j] = l;
            else
              bv[j] = prop.lselect(e, l, bv[j]);
          }
          first = false;
        });

      if(first)
        bv = prop.new_variables(width);
    }
  }
  else
    return conversion_failed(expr);

  return bv;
}

/// index operator with constant index
bvt boolbvt::convert_index(
  const exprt &array,
  const mp_integer &index)
{
  const array_typet &array_type = to_array_type(array.type());

  std::size_t width = boolbv_width(array_type.element_type());

  // TODO: If the underlying array can use one of the
  // improvements given above then it may be better to use
  // the array theory for short chains of updates and then
  // the improved array handling rather than full flattening.
  // Note that the calculation is non-trivial as the cost of
  // full flattening is amortised against all uses of
  // the array (constant and variable indexes) and updated
  // versions of it.

  const bvt &tmp=convert_bv(array); // recursive call

  mp_integer offset=index*width;

  if(offset>=0 &&
     offset+width<=mp_integer(tmp.size()))
  {
    // in bounds

    // The assertion below is disabled as we want to be able
    // to run CBMC without simplifier.
    // Expression simplification should remove these cases
    // assert(array.id()!=ID_array_of &&
    //       array.id()!=ID_array);
    // If not there are large improvements possible as above

    std::size_t offset_int = numeric_cast_v<std::size_t>(offset);
    return bvt(tmp.begin() + offset_int, tmp.begin() + offset_int + width);
  }
  else if(array.id() == ID_member || array.id() == ID_index)
  {
    // out of bounds for the component, but not necessarily outside the bounds
    // of the underlying object
    object_descriptor_exprt o;
    o.build(array, ns);
    CHECK_RETURN(o.offset().id() != ID_unknown);

    const auto subtype_bytes_opt =
      pointer_offset_size(array_type.element_type(), ns);
    CHECK_RETURN(subtype_bytes_opt.has_value());

    exprt new_offset = simplify_expr(
      plus_exprt(
        o.offset(), from_integer(index * (*subtype_bytes_opt), o.offset().type())),
      ns);

    byte_extract_exprt be =
      make_byte_extract(o.root_object(), new_offset, array_type.element_type());

    return convert_bv(be);
  }
  else if(
    array.id() == ID_byte_extract_big_endian ||
    array.id() == ID_byte_extract_little_endian)
  {
    const byte_extract_exprt &byte_extract_expr = to_byte_extract_expr(array);

    const auto subtype_bytes_opt =
      pointer_offset_size(array_type.element_type(), ns);
    CHECK_RETURN(subtype_bytes_opt.has_value());

    // add offset to index
    exprt new_offset = simplify_expr(
      plus_exprt{
        byte_extract_expr.offset(),
        from_integer(
          index * (*subtype_bytes_opt), byte_extract_expr.offset().type())},
      ns);

    byte_extract_exprt be = byte_extract_expr;
    be.offset() = new_offset;
    be.type() = array_type.element_type();

    return convert_bv(be);
  }
  else
  {
    // out of bounds
    return prop.new_variables(width);
  }
}
