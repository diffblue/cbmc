/*******************************************************************\

Module: Unit tests for layout_compatibility

Author: Michael Tautschnig

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/ieee_float.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <linking/layout_compatibility.h>
#include <testing-utils/use_catch.h>

/// Add a struct or union type to \p symbol_table and return its tag type.
static typet add_tag(
  symbol_tablet &symbol_table,
  const irep_idt &name,
  const struct_union_typet &type)
{
  type_symbolt symbol{"tag-" + id2string(name), type, ID_C};
  symbol.base_name = name;
  symbol_table.add(symbol);
  if(type.id() == ID_struct)
    return struct_tag_typet{symbol.name};
  return union_tag_typet{symbol.name};
}

static struct_union_typet::componentt padding(const irep_idt &name, int bits)
{
  struct_union_typet::componentt component{name, unsignedbv_typet(bits)};
  component.set_is_padding(true);
  return component;
}

TEST_CASE("layout_compatibility", "[core][linking][layout_compatibility]")
{
  config.ansi_c.set_LP64();
  config.ansi_c.endianness = configt::ansi_ct::endiannesst::IS_LITTLE_ENDIAN;

  symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  const unsignedbv_typet u8{8};
  const unsignedbv_typet u32{32};
  const unsignedbv_typet u64{64};
  const signedbv_typet s32{32};
  const pointer_typet u32_ptr = pointer_type(u32);
  const typet f32 = ieee_float_spect::single_precision().to_type();
  const typet f64 = ieee_float_spect::double_precision().to_type();

  // Rust's () and the None variant of an Option: zero-sized structs
  const typet unit = add_tag(symbol_table, "Unit", struct_typet{{}});
  // Option<&u32> as Kani generates it: struct { struct { u32 *0; } Some; }
  const typet some =
    add_tag(symbol_table, "Option::Some", struct_typet{{{"0", u32_ptr}}});
  const typet option =
    add_tag(symbol_table, "Option", struct_typet{{{"Some", some}}});
  // an Option with an explicit, zero-sized None member
  const typet option_with_none = add_tag(
    symbol_table,
    "OptionWithNone",
    struct_typet{{{"None", unit}, {"Some", some}}});

  SECTION("equal types")
  {
    typet u32_with_comment = u32;
    u32_with_comment.set(ID_C_c_type, ID_unsigned_int);
    REQUIRE(
      layout_compatibility(u32, u32_with_comment, ns) ==
      layout_compatibilityt::IDENTICAL);
  }

  SECTION("void and zero-sized types")
  {
    // a source with side effects is evaluated
    const side_effect_expr_function_callt call{
      symbol_exprt{"g", code_typet{{}, empty_typet{}}}, {}, empty_typet{}, {}};
    const exprt unit_value = layout_convert(call, unit, ns);
    REQUIRE(unit_value.id() == ID_comma);
    REQUIRE(to_binary_expr(unit_value).op0() == call);

    REQUIRE(
      layout_compatibility(empty_typet{}, unit, ns) ==
      layout_compatibilityt::REPRESENTATION);
    REQUIRE(
      layout_compatibility(unit, empty_typet{}, ns) ==
      layout_compatibilityt::REPRESENTATION);
    REQUIRE(
      layout_compatibility(empty_typet{}, u32, ns) ==
      layout_compatibilityt::INCOMPATIBLE);
  }

  SECTION("pointers")
  {
    REQUIRE(
      layout_compatibility(u32_ptr, pointer_type(empty_typet{}), ns) ==
      layout_compatibilityt::REPRESENTATION);
    REQUIRE(
      layout_compatibility(u32_ptr, u64, ns) ==
      layout_compatibilityt::REINTERPRET);
  }

  SECTION("wrappers of a pointer")
  {
    REQUIRE(
      layout_compatibility(option, u32_ptr, ns) ==
      layout_compatibilityt::REPRESENTATION);
    REQUIRE(
      layout_compatibility(u32_ptr, option_with_none, ns) ==
      layout_compatibilityt::REPRESENTATION);
    REQUIRE(
      layout_compatibility(option, option_with_none, ns) ==
      layout_compatibilityt::REPRESENTATION);

    const symbol_exprt x{"x", option};
    REQUIRE(
      layout_convert(x, u32_ptr, ns) ==
      member_exprt{member_exprt{x, "Some", some}, "0", u32_ptr});

    const symbol_exprt p{"p", u32_ptr};
    const exprt wrapped = layout_convert(p, option_with_none, ns);
    REQUIRE(wrapped.id() == ID_struct);
    REQUIRE(wrapped.type() == option_with_none);
    REQUIRE(wrapped.operands().size() == 2);
    REQUIRE(wrapped.operands()[1] == struct_exprt{{p}, some});
  }

  SECTION("structs with other tags, member names and zero-sized members")
  {
    const typet rust_pair = add_tag(
      symbol_table,
      "Pair",
      struct_typet{{{"a", u32}, {"b", u8}, padding("$pad2", 24)}});
    const typet c_pair = add_tag(
      symbol_table,
      "pair",
      struct_typet{{{"x", u32}, {"none", unit}, {"y", u8}, padding("p", 24)}});
    REQUIRE(
      layout_compatibility(rust_pair, c_pair, ns) ==
      layout_compatibilityt::REPRESENTATION);

    const symbol_exprt s{"s", rust_pair};
    const exprt converted = layout_convert(s, c_pair, ns);
    REQUIRE(converted.id() == ID_struct);
    REQUIRE(converted.operands().size() == 4);
    REQUIRE(converted.operands()[0] == member_exprt{s, "a", u32});
    REQUIRE(converted.operands()[2] == member_exprt{s, "b", u8});
    // padding keeps the bytes of the source
    REQUIRE(
      converted.operands()[3] ==
      make_byte_extract(
        s, from_integer(5, c_index_type()), unsignedbv_typet{24}));

    // a source with side effects is evaluated once
    const side_effect_expr_function_callt call{
      symbol_exprt{"f", code_typet{{}, rust_pair}}, {}, rust_pair, {}};
    REQUIRE(
      layout_convert(call, c_pair, ns) ==
      make_byte_extract(call, from_integer(0, c_index_type()), c_pair));

    // the same members at other offsets
    const typet reordered = add_tag(
      symbol_table,
      "reordered",
      struct_typet{{{"b", u8}, padding("p", 24), {"a", u32}}});
    REQUIRE(
      layout_compatibility(rust_pair, reordered, ns) ==
      layout_compatibilityt::REINTERPRET);
  }

  SECTION("a struct that wraps the discriminant of an enum")
  {
    // #[repr(C)] enum Color { ... } as Kani generates it
    const typet cases = add_tag(symbol_table, "Color-union", union_typet{{}});
    const typet color = add_tag(
      symbol_table, "Color", struct_typet{{{"case", u32}, {"cases", cases}}});
    REQUIRE(
      layout_compatibility(color, u32, ns) ==
      layout_compatibilityt::REPRESENTATION);
    REQUIRE(
      layout_compatibility(color, s32, ns) ==
      layout_compatibilityt::REINTERPRET);
  }

  SECTION("incomplete and other types")
  {
    struct_typet incomplete;
    incomplete.make_incomplete();
    const typet incomplete_tag =
      add_tag(symbol_table, "incomplete", incomplete);
    REQUIRE(
      layout_compatibility(incomplete_tag, empty_typet{}, ns) ==
      layout_compatibilityt::INCOMPATIBLE);

    const typet two_floats =
      add_tag(symbol_table, "re_im", struct_typet{{{"re", f32}, {"im", f32}}});
    REQUIRE(
      layout_compatibility(complex_typet{f32}, two_floats, ns) ==
      layout_compatibilityt::REINTERPRET);
  }

  SECTION("wrappers on both sides")
  {
    // each level can be unwrapped on either side; matching must not take
    // exponential time
    typet from = u32;
    typet to = s32;
    for(int depth = 0; depth < 40; ++depth)
    {
      from = add_tag(
        symbol_table,
        "from" + std::to_string(depth),
        struct_typet{{{"m", from}}});
      to = add_tag(
        symbol_table, "to" + std::to_string(depth), struct_typet{{{"m", to}}});
    }
    REQUIRE(
      layout_compatibility(from, to, ns) == layout_compatibilityt::REINTERPRET);
  }

  SECTION("integers")
  {
    REQUIRE(
      layout_compatibility(u32, s32, ns) == layout_compatibilityt::REINTERPRET);
    REQUIRE(
      layout_compatibility(u32, u64, ns) ==
      layout_compatibilityt::INCOMPATIBLE);

    // a Boolean is converted by its bits, not by its truth value
    const symbol_exprt b{"b", u8};
    REQUIRE(
      layout_compatibility(u8, c_bool_typet{8}, ns) ==
      layout_compatibilityt::REINTERPRET);
    REQUIRE(
      layout_convert(b, c_bool_typet{8}, ns) ==
      make_byte_extract(b, from_integer(0, c_index_type()), c_bool_typet{8}));
  }

  SECTION("floating-point values")
  {
    // linking has always accepted a float for an integer of the same width
    // (e.g., in Xen); the bits are reinterpreted
    REQUIRE(
      layout_compatibility(f32, u32, ns) == layout_compatibilityt::REINTERPRET);
    const symbol_exprt f{"f", f32};
    REQUIRE(
      layout_convert(f, u32, ns) ==
      make_byte_extract(f, from_integer(0, c_index_type()), u32));
    REQUIRE(
      layout_compatibility(f32, u64, ns) ==
      layout_compatibilityt::INCOMPATIBLE);

    const typet wrapped_float =
      add_tag(symbol_table, "F", struct_typet{{{"f", f32}}});
    REQUIRE(
      layout_compatibility(wrapped_float, f32, ns) ==
      layout_compatibilityt::REPRESENTATION);

    const typet two_floats =
      add_tag(symbol_table, "FF", struct_typet{{{"a", f32}, {"b", f32}}});
    const typet two_ints =
      add_tag(symbol_table, "II", struct_typet{{{"a", u32}, {"b", u32}}});
    REQUIRE(
      layout_compatibility(two_floats, f64, ns) ==
      layout_compatibilityt::REINTERPRET);
    REQUIRE(
      layout_compatibility(two_ints, u64, ns) ==
      layout_compatibilityt::REINTERPRET);
    REQUIRE(
      layout_compatibility(two_ints, two_floats, ns) ==
      layout_compatibilityt::REINTERPRET);
  }
}
