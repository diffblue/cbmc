/*******************************************************************\

Module: Unit tests of expression size/offset computation

Author: Michael Tautschnig

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/cmdline.h>
#include <util/config.h>
#include <util/ieee_float.h>
#include <util/namespace.h>
#include <util/pointer_offset_size.h>
#include <util/std_expr.h>

#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

TEST_CASE("Build subexpression to access element at offset into array")
{
  // this test does require a proper architecture to be set so that byte extract
  // uses adequate endianness
  cmdlinet cmdline;
  config.set(cmdline);

  const namespacet &ns = empty_namespace;

  const signedbv_typet t(32);

  array_typet array_type(t, from_integer(2, size_type()));
  symbol_exprt a("array", array_type);

  {
    const auto result = get_subexpression_at_offset(a, bytest{0}, t, ns);
    REQUIRE(result.value() == index_exprt(a, from_integer(0, c_index_type())));
  }

  {
    const auto result = get_subexpression_at_offset(a, bytest{32 / 8}, t, ns);
    REQUIRE(result.value() == index_exprt(a, from_integer(1, c_index_type())));
  }

  {
    const auto result =
      get_subexpression_at_offset(a, from_integer(0, size_type()), t, ns);
    REQUIRE(result.value() == index_exprt(a, from_integer(0, c_index_type())));
  }

  {
    const auto result =
      get_subexpression_at_offset(a, size_of_expr(t, ns).value(), t, ns);
    REQUIRE(result.value() == index_exprt(a, from_integer(1, c_index_type())));
  }

  {
    const signedbv_typet small_t(8);
    const auto result = get_subexpression_at_offset(a, bytest{1}, small_t, ns);
    REQUIRE(
      result.value() == make_byte_extract(
                          index_exprt(a, from_integer(0, c_index_type())),
                          from_integer(1, c_index_type()),
                          small_t));
  }

  {
    const signedbv_typet int16_t(16);
    const auto result = get_subexpression_at_offset(a, bytest{3}, int16_t, ns);
    // At offset 3 there are only 8 bits remaining in an element of type t so
    // not enough to fill a 16 bit int, so this cannot be transformed in an
    // index_exprt.
    REQUIRE(
      result.value() ==
      make_byte_extract(a, from_integer(3, c_index_type()), int16_t));
  }
}

TEST_CASE("Build subexpression to access element at offset into struct")
{
  // this test does require a proper architecture to be set so that byte extract
  // uses adequate endianness
  cmdlinet cmdline;
  config.set(cmdline);

  const namespacet &ns = empty_namespace;

  const signedbv_typet t(32);

  struct_typet st({{"foo", t}, {"bar", t}});

  symbol_exprt s("struct", st);

  {
    const auto result = get_subexpression_at_offset(s, bytest{0}, t, ns);
    REQUIRE(result.value() == member_exprt(s, "foo", t));
  }

  {
    const auto result = get_subexpression_at_offset(s, bytest{32 / 8}, t, ns);
    REQUIRE(result.value() == member_exprt(s, "bar", t));
  }

  {
    const auto result =
      get_subexpression_at_offset(s, from_integer(0, size_type()), t, ns);
    REQUIRE(result.value() == member_exprt(s, "foo", t));
  }

  {
    const auto result =
      get_subexpression_at_offset(s, size_of_expr(t, ns).value(), t, ns);
    REQUIRE(result.value() == member_exprt(s, "bar", t));
  }

  {
    const signedbv_typet small_t(8);
    const auto result = get_subexpression_at_offset(s, bytest{1}, small_t, ns);
    REQUIRE(
      result.value() ==
      make_byte_extract(
        member_exprt(s, "foo", t), from_integer(1, c_index_type()), small_t));
  }
}

TEST_CASE("is_zero_width predicate", "[core][util][pointer_offset_size]")
{
  cmdlinet cmdline;
  config.set(cmdline);

  symbol_tablet symbol_table;
  namespacet ns(symbol_table);

  // Trivial cases.
  REQUIRE(is_zero_width(empty_typet{}, ns));
  REQUIRE_FALSE(is_zero_width(signedbv_typet{32}, ns));

  // Zero-width bitvector. bv_typet permits a zero width.
  REQUIRE(is_zero_width(bv_typet{0}, ns));

  // Struct with all-empty components is zero-width.
  {
    struct_typet st({{"a", empty_typet{}}, {"b", empty_typet{}}});
    REQUIRE(is_zero_width(st, ns));
  }

  // Struct with at least one non-zero-width component is not zero-width.
  {
    struct_typet st({{"a", empty_typet{}}, {"b", signedbv_typet{32}}});
    REQUIRE_FALSE(is_zero_width(st, ns));
  }

  // Array of empty type is zero-width regardless of size — the predicate
  // deliberately ignores the array length, since we may still need to
  // model out-of-bounds accesses.
  {
    array_typet at_const(empty_typet{}, from_integer(2, size_type()));
    REQUIRE(is_zero_width(at_const, ns));

    array_typet at_sym(empty_typet{}, symbol_exprt{"n", size_type()});
    REQUIRE(is_zero_width(at_sym, ns));
  }

  // struct_tag_typet that resolves (via symbol table) to an empty struct
  // is zero-width — exercises the tag-following recursion.
  {
    type_symbolt empty_struct_symbol{
      "empty_struct_t",
      struct_typet({{"a", empty_typet{}}, {"b", empty_typet{}}}),
      ID_C};
    symbol_table.insert(empty_struct_symbol);

    struct_tag_typet stag{empty_struct_symbol.name};
    REQUIRE(is_zero_width(stag, ns));
  }

  // c_enum_tag_typet recurses into the underlying c_enum_typet, which
  // recurses into its subtype. A regular C enum (signed int subtype)
  // is not zero-width. (Behaviour changed in this PR — the predicate
  // previously fell through to `return false` for any tag kind other
  // than struct/union, which happened to give the correct answer for
  // this case but was an unprincipled coincidence.)
  {
    c_enum_typet enum_signed_int{signed_int_type()};
    type_symbolt enum_symbol{"my_enum_t", enum_signed_int, ID_C};
    symbol_table.insert(enum_symbol);

    c_enum_tag_typet etag{enum_symbol.name};
    REQUIRE_FALSE(is_zero_width(etag, ns));
  }

  // Hypothetical zero-width c_enum: subtype is zero-width, so the
  // resolved enum is too. Without this PR's added arm the predicate
  // would have returned false here.
  {
    c_enum_typet enum_empty{empty_typet{}};
    type_symbolt zw_enum_symbol{"zero_width_enum_t", enum_empty, ID_C};
    symbol_table.insert(zw_enum_symbol);

    c_enum_tag_typet zw_etag{zw_enum_symbol.name};
    REQUIRE(is_zero_width(zw_etag, ns));

    // The unwrapped c_enum_typet itself also recurses into its subtype.
    REQUIRE(is_zero_width(enum_empty, ns));
  }
}

TEST_CASE(
  "Build subexpression to access offset into union literal",
  "[core][util][pointer_offset_size][get_subexpression_at_offset]")
{
  cmdlinet cmdline;
  config.set(cmdline);
  const auto saved_endianness = config.ansi_c.endianness;
  config.ansi_c.endianness = configt::ansi_ct::endiannesst::IS_LITTLE_ENDIAN;

  const namespacet &ns = empty_namespace;
  const unsignedbv_typet u8(8);
  const unsignedbv_typet u32(32);
  const unsignedbv_typet u64(64);

  // Active non-first struct variant covers target: recurse into its operand,
  // avoiding a cross-member read through an earlier union component.
  {
    const struct_typet close_t({{"pad", u64}, {"len", u64}});
    const struct_typet open_t({{"pad", u64}, {"len", u64}, {"sym", u32}});
    const union_typet cases_t({{"Close", close_t}, {"Open", open_t}});

    const struct_exprt open_lit(
      {symbol_exprt("p", u64), from_integer(1, u64), symbol_exprt("s", u32)},
      open_t);
    const union_exprt u("Open", open_lit, cases_t);

    const auto at_len = get_subexpression_at_offset(u, bytest{8}, u64, ns);
    REQUIRE(at_len.has_value());
    REQUIRE(*at_len == member_exprt(open_lit, "len", u64));

    // Exact type match at offset 0 returns the active operand directly.
    const auto whole = get_subexpression_at_offset(u, bytest{0}, open_t, ns);
    REQUIRE(whole.has_value());
    REQUIRE(*whole == open_lit);
  }

  // Reads partially or wholly past the active member must NOT read from the
  // active operand; they fall through to the covering union component.
  {
    const struct_typet big_t({{"lo", u32}, {"hi", u32}});
    const union_typet tail_t({{"big", big_t}, {"small", u32}});
    const symbol_exprt small_val("small_val", u32);
    const union_exprt u("small", small_val, tail_t);

    const auto in_range = get_subexpression_at_offset(u, bytest{0}, u32, ns);
    REQUIRE(in_range.has_value());
    REQUIRE(*in_range == small_val);

    const auto past_end = get_subexpression_at_offset(u, bytest{4}, u32, ns);
    REQUIRE(past_end.has_value());
    REQUIRE(
      *past_end == member_exprt(member_exprt(u, "big", big_t), "hi", u32));

    const auto straddle = get_subexpression_at_offset(u, bytest{2}, u32, ns);
    REQUIRE(straddle.has_value());
    REQUIRE(
      *straddle ==
      make_byte_extract(
        member_exprt(u, "big", big_t), from_integer(2, c_index_type()), u32));

    // Negative offset must bail out of the active-member shortcut.
    const auto neg = get_subexpression_at_offset(u, bytest{-1}, u8, ns);
    REQUIRE(neg.has_value());
    REQUIRE(
      *neg ==
      make_byte_extract(
        member_exprt(u, "big", big_t), from_integer(-1, c_index_type()), u8));
  }

  // Direct bitfields (as active operand or target) bail out conservatively.
  {
    const c_bit_field_typet bf8(u8, 8);
    const union_typet u_bf_t({{"raw", u8}, {"bf", bf8}});
    const symbol_exprt bf_val("bf_val", bf8);
    const union_exprt u("bf", bf_val, u_bf_t);

    const auto res_op_bf = get_subexpression_at_offset(u, bytest{0}, u8, ns);
    REQUIRE(res_op_bf.has_value());
    REQUIRE(*res_op_bf == member_exprt(u, "raw", u8));

    const symbol_exprt raw_val("raw_val", u8);
    const union_exprt u_raw("raw", raw_val, u_bf_t);
    const auto res_target_bf =
      get_subexpression_at_offset(u_raw, bytest{0}, bf8, ns);
    REQUIRE(res_target_bf.has_value());
    REQUIRE(
      *res_target_bf ==
      make_byte_extract(
        member_exprt(u_raw, "raw", u8), from_integer(0, c_index_type()), bf8));
  }

  // Non-byte-aligned (bool) or zero-width types bail out conservatively.
  {
    const union_typet u_bool_t({{"raw", u8}, {"flag", bool_typet()}});
    const union_exprt u_b("flag", symbol_exprt("b", bool_typet()), u_bool_t);
    const auto res_bool = get_subexpression_at_offset(u_b, bytest{0}, u8, ns);
    REQUIRE(res_bool.has_value());
    REQUIRE(*res_bool == member_exprt(u_b, "raw", u8));

    const union_typet u_zw_t({{"raw", u8}, {"empty", empty_typet()}});
    const union_exprt u_z("empty", nil_exprt(), u_zw_t);
    const auto res_zw = get_subexpression_at_offset(u_z, bytest{0}, u8, ns);
    REQUIRE(res_zw.has_value());
    REQUIRE(*res_zw == member_exprt(u_z, "raw", u8));
  }

  // Type punning (float <-> u32) preserves exact endianness on LE and BE.
  {
    const floatbv_typet f32 = ieee_float_spect::single_precision().to_type();
    const union_typet pun_t({{"bits", u32}, {"f", f32}});
    const symbol_exprt f_val("f_val", f32);
    const union_exprt u("f", f_val, pun_t);

    config.ansi_c.endianness = configt::ansi_ct::endiannesst::IS_LITTLE_ENDIAN;
    const auto res_le = get_subexpression_at_offset(u, bytest{0}, u32, ns);
    REQUIRE(res_le.has_value());
    REQUIRE(
      *res_le == byte_extract_exprt(
                   ID_byte_extract_little_endian,
                   f_val,
                   from_integer(0, c_index_type()),
                   config.ansi_c.char_width,
                   u32));

    config.ansi_c.endianness = configt::ansi_ct::endiannesst::IS_BIG_ENDIAN;
    const auto res_be = get_subexpression_at_offset(u, bytest{0}, u32, ns);
    REQUIRE(res_be.has_value());
    REQUIRE(
      *res_be == byte_extract_exprt(
                   ID_byte_extract_big_endian,
                   f_val,
                   from_integer(0, c_index_type()),
                   config.ansi_c.char_width,
                   u32));

    // Unconfigured endianness must bail out of the active-member shortcut.
    config.ansi_c.endianness = configt::ansi_ct::endiannesst::NO_ENDIANNESS;
    const auto res_none = get_subexpression_at_offset(u, bytest{0}, u32, ns);
    REQUIRE(res_none.has_value());
    REQUIRE(*res_none == member_exprt(u, "bits", u32));

    config.ansi_c.endianness = configt::ansi_ct::endiannesst::IS_LITTLE_ENDIAN;
  }

  // Pointer types: same-width pointer cast succeeds; ptr32 / unequal-width
  // bail.
  {
    const pointer_typet p64_v = pointer_type(empty_typet());
    const pointer_typet p64_u = pointer_type(u32);
    const union_typet ptr_u_t({{"v", p64_v}, {"u", p64_u}});
    const symbol_exprt p_val("p_val", p64_u);
    const union_exprt u("u", p_val, ptr_u_t);

    const auto same_w = get_subexpression_at_offset(u, bytest{0}, p64_v, ns);
    REQUIRE(same_w.has_value());
    REQUIRE(*same_w == typecast_exprt(p_val, p64_v));

    pointer_typet p32_u = pointer_typet(u32, 32);
    p32_u.set(ID_C_ptr32, true);
    const union_typet ptr32_u_t({{"v", p64_v}, {"p32", p32_u}});
    const union_exprt u32p("p32", symbol_exprt("p32_val", p32_u), ptr32_u_t);
    const auto res_p32 =
      get_subexpression_at_offset(u32p, bytest{0}, p32_u, ns);
    REQUIRE(res_p32.has_value());
    // Bails out of active-member shortcut and falls back to stock union member.
    REQUIRE(*res_p32 == typecast_exprt(member_exprt(u32p, "v", p64_v), p32_u));

    const pointer_typet p32_raw = pointer_typet(u32, 32);
    const union_typet ptr_diffw_t({{"v", p64_v}, {"u", p64_u}});
    const union_exprt u_diffw("u", p_val, ptr_diffw_t);
    const auto res_diffw =
      get_subexpression_at_offset(u_diffw, bytest{0}, p32_raw, ns);
    REQUIRE(res_diffw.has_value());
    // Bails out of active-member shortcut and falls back to stock union member.
    REQUIRE(
      *res_diffw == typecast_exprt(member_exprt(u_diffw, "v", p64_v), p32_raw));
  }

  // Nested union literals recurse cleanly through both active members.
  {
    const struct_typet s1_t({{"pad", u32}, {"v", u32}});
    const struct_typet s2_t({{"pad", u32}, {"v", u32}, {"extra", u32}});
    const union_typet inner_t({{"s1", s1_t}, {"s2", s2_t}});
    const union_typet outer_t({{"flat", s1_t}, {"nested", inner_t}});

    const struct_exprt s2_lit(
      {symbol_exprt("p", u32), from_integer(42, u32), symbol_exprt("e", u32)},
      s2_t);
    const union_exprt inner_u("s2", s2_lit, inner_t);
    const union_exprt outer_u("nested", inner_u, outer_t);

    const auto res_nested =
      get_subexpression_at_offset(outer_u, bytest{4}, u32, ns);
    REQUIRE(res_nested.has_value());
    REQUIRE(*res_nested == member_exprt(s2_lit, "v", u32));
  }

  config.ansi_c.endianness = saved_endianness;
}
