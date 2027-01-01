/*******************************************************************\

 Module: Unit tests for byte_extract/byte_update lowering

 Author: Michael Tautschnig

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/cmdline.h>
#include <util/config.h>
#include <util/cout_message.h>
#include <util/expr_util.h>
#include <util/pointer_offset_size.h>
#include <util/simplify_expr.h>
#include <util/simplify_utils.h>
#include <util/std_types.h>
#include <util/string_constant.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

TEST_CASE("byte extract and bits", "[core][util][lowering][byte_extract]")
{
  // this test does require a proper architecture to be set so that byte extract
  // uses adequate endianness
  cmdlinet cmdline;
  config.set(cmdline);

  const namespacet &ns = empty_namespace;

  const unsignedbv_typet u16{16};
  const exprt sixteen_bits = from_integer(0x1234, u16);
  const array_typet bit_array_type{bv_typet{1}, from_integer(16, size_type())};

  bool little_endian;
  GIVEN("Little endian")
  {
    little_endian = true;

    const auto bit_string = expr2bits(sixteen_bits, little_endian, ns);
    REQUIRE(bit_string.has_value());
    REQUIRE(bit_string->size() == 16);

    const auto array_of_bits =
      bits2expr(*bit_string, bit_array_type, little_endian, ns);
    REQUIRE(array_of_bits.has_value());

    const auto bit_string2 = expr2bits(*array_of_bits, little_endian, ns);
    REQUIRE(bit_string2.has_value());
    REQUIRE(*bit_string == *bit_string2);

    const byte_extract_exprt be1{
      little_endian ? ID_byte_extract_little_endian
                    : ID_byte_extract_big_endian,
      sixteen_bits,
      from_integer(0, c_index_type()),
      config.ansi_c.char_width,
      bit_array_type};
    const exprt lower_be1 = lower_byte_extract(be1, ns);
    REQUIRE(lower_be1 == *array_of_bits);
  }

  GIVEN("Big endian")
  {
    little_endian = false;

    const auto bit_string = expr2bits(sixteen_bits, little_endian, ns);
    REQUIRE(bit_string.has_value());
    REQUIRE(bit_string->size() == 16);

    const auto array_of_bits =
      bits2expr(*bit_string, bit_array_type, little_endian, ns);
    REQUIRE(array_of_bits.has_value());

    const auto bit_string2 = expr2bits(*array_of_bits, little_endian, ns);
    REQUIRE(bit_string2.has_value());
    REQUIRE(*bit_string == *bit_string2);

    const byte_extract_exprt be1{
      little_endian ? ID_byte_extract_little_endian
                    : ID_byte_extract_big_endian,
      sixteen_bits,
      from_integer(0, c_index_type()),
      config.ansi_c.char_width,
      bit_array_type};
    const exprt lower_be1 = lower_byte_extract(be1, ns);
    REQUIRE(lower_be1 == *array_of_bits);
  }
}

SCENARIO("byte_extract_lowering", "[core][util][lowering][byte_extract]")
{
  // this test does require a proper architecture to be set so that byte extract
  // uses adequate endianness
  cmdlinet cmdline;
  config.set(cmdline);

  const namespacet &ns = empty_namespace;

  GIVEN("A byte_extract over a POD")
  {
    const exprt deadbeef = from_integer(0xdeadbeef, unsignedbv_typet(32));
    const byte_extract_exprt be1(
      ID_byte_extract_little_endian,
      deadbeef,
      from_integer(1, c_index_type()),
      config.ansi_c.char_width,
      signedbv_typet(config.ansi_c.char_width));

    THEN("byte_extract lowering yields the expected value")
    {
      const exprt lower_be1 = lower_byte_extract(be1, ns);
      const exprt lower_be1_s = simplify_expr(lower_be1, ns);

      REQUIRE(!has_subexpr(lower_be1, ID_byte_extract_little_endian));
      REQUIRE(lower_be1.type() == be1.type());
      REQUIRE(lower_be1_s == from_integer(0xbe, signedbv_typet(8)));

      byte_extract_exprt be2 = be1;
      be2.id(ID_byte_extract_big_endian);
      const exprt lower_be2 = lower_byte_extract(be2, ns);
      const exprt lower_be2_s = simplify_expr(lower_be2, ns);

      REQUIRE(!has_subexpr(lower_be2, ID_byte_extract_big_endian));
      REQUIRE(lower_be2.type() == be2.type());
      REQUIRE(lower_be2_s == from_integer(0xad, signedbv_typet(8)));
    }
  }

  GIVEN("A an unbounded byte_extract over a bounded operand")
  {
    const exprt deadbeef = from_integer(0xdeadbeef, unsignedbv_typet(32));
    const byte_extract_exprt be1(
      ID_byte_extract_little_endian,
      deadbeef,
      from_integer(1, c_index_type()),
      config.ansi_c.char_width,
      struct_typet(
        {{"unbounded_array",
          array_typet(
            unsignedbv_typet(16), exprt(ID_infinity, size_type()))}}));

    THEN("byte_extract lowering does not raise an exception")
    {
      const exprt lower_be1 = lower_byte_extract(be1, ns);

      REQUIRE(!has_subexpr(lower_be1, ID_byte_extract_little_endian));
      REQUIRE(lower_be1.type() == be1.type());

      byte_extract_exprt be2 = be1;
      be2.id(ID_byte_extract_big_endian);
      const exprt lower_be2 = lower_byte_extract(be2, ns);

      REQUIRE(!has_subexpr(lower_be2, ID_byte_extract_big_endian));
      REQUIRE(lower_be2.type() == be2.type());
    }
  }

  GIVEN("A an unbounded union byte_extract over a bounded operand")
  {
    const exprt deadbeef = from_integer(0xdeadbeef, unsignedbv_typet(32));
    const byte_extract_exprt be1(
      ID_byte_extract_little_endian,
      deadbeef,
      from_integer(1, c_index_type()),
      config.ansi_c.char_width,
      union_typet(
        {{"unbounded_array",
          array_typet(
            unsignedbv_typet(16), exprt(ID_infinity, size_type()))}}));

    THEN("byte_extract lowering does not raise an exception")
    {
      const exprt lower_be1 = lower_byte_extract(be1, ns);

      REQUIRE(!has_subexpr(lower_be1, ID_byte_extract_little_endian));
      REQUIRE(lower_be1.type() == be1.type());

      byte_extract_exprt be2 = be1;
      be2.id(ID_byte_extract_big_endian);
      const exprt lower_be2 = lower_byte_extract(be2, ns);

      REQUIRE(!has_subexpr(lower_be2, ID_byte_extract_big_endian));
      REQUIRE(lower_be2.type() == be2.type());
    }
  }

  GIVEN("A an empty union byte_extract over a bounded operand")
  {
    const exprt deadbeef = from_integer(0xdeadbeef, unsignedbv_typet(32));
    const byte_extract_exprt be1(
      ID_byte_extract_little_endian,
      deadbeef,
      from_integer(1, c_index_type()),
      config.ansi_c.char_width,
      union_typet{});

    THEN("byte_extract lowering does not raise an exception")
    {
      const exprt lower_be1 = lower_byte_extract(be1, ns);

      REQUIRE(!has_subexpr(lower_be1, ID_byte_extract_little_endian));
      REQUIRE(lower_be1.type() == be1.type());

      byte_extract_exprt be2 = be1;
      be2.id(ID_byte_extract_big_endian);
      const exprt lower_be2 = lower_byte_extract(be2, ns);

      REQUIRE(!has_subexpr(lower_be2, ID_byte_extract_big_endian));
      REQUIRE(lower_be2.type() == be2.type());
    }
  }

  GIVEN("A a byte_extract from a string constant")
  {
    string_constantt s("ABCD");
    const byte_extract_exprt be1(
      ID_byte_extract_little_endian,
      s,
      from_integer(1, c_index_type()),
      config.ansi_c.char_width,
      unsignedbv_typet(16));

    THEN("byte_extract lowering yields the expected value")
    {
      const exprt lower_be1 = lower_byte_extract(be1, ns);

      REQUIRE(!has_subexpr(lower_be1, ID_byte_extract_little_endian));
      REQUIRE(lower_be1.type() == be1.type());
      REQUIRE(
        lower_be1 == from_integer((int{'C'} << 8) + 'B', unsignedbv_typet(16)));

      byte_extract_exprt be2 = be1;
      be2.id(ID_byte_extract_big_endian);
      const exprt lower_be2 = lower_byte_extract(be2, ns);

      REQUIRE(!has_subexpr(lower_be2, ID_byte_extract_big_endian));
      REQUIRE(lower_be2.type() == be2.type());
      REQUIRE(
        lower_be2 == from_integer((int{'B'} << 8) + 'C', unsignedbv_typet(16)));
    }
  }

  GIVEN("A collection of types")
  {
    unsignedbv_typet u8(8);
    signedbv_typet s8(8);
    unsignedbv_typet u16(16);
    signedbv_typet s16(16);
    unsignedbv_typet u32(32);
    signedbv_typet s32(32);
    unsignedbv_typet u64(64);
    signedbv_typet s64(64);

    constant_exprt size = from_integer(8, size_type());

    std::vector<typet> types = {
      struct_typet({{"comp1", u16}, {"comp2", u16}}),
      struct_typet({{"comp1", u32}, {"comp2", u64}}),
      struct_typet(
        {{"comp1", u32},
         {"compX", c_bit_field_typet(u8, 4)},
         {"pad", c_bit_field_typet(u8, 4)},
         {"comp2", u8}}),
      union_typet({{"compA", u32}, {"compB", u64}}),
      c_enum_typet(u16),
      c_enum_typet(unsignedbv_typet(128)),
      array_typet(u8, size),
      array_typet(s32, size),
      array_typet(u64, size),
      array_typet{bv_typet{1}, from_integer(128, size_type())},
      array_typet{bv_typet{3}, from_integer(40, size_type())},
      array_typet{bv_typet{12}, from_integer(10, size_type())},
      // arrays of arrays whose elements are not whole bytes either, the last
      // one not filling its last byte
      array_typet{
        array_typet{bv_typet{3}, from_integer(2, size_type())},
        from_integer(20, size_type())},
      array_typet{
        array_typet{bv_typet{1}, from_integer(4, size_type())},
        from_integer(30, size_type())},
      array_typet{
        array_typet{bv_typet{1}, from_integer(2, size_type())},
        from_integer(2, size_type())},
      unsignedbv_typet(24),
      unsignedbv_typet(128),
      signedbv_typet(24),
      signedbv_typet(128),
      // widths that are not a multiple of the byte size: the bits at the
      // lowest address are the least significant bits of a byte on
      // little-endian targets, and the most significant ones on big-endian
      // targets
      c_bit_field_typet(u8, 5),
      c_bit_field_typet(u32, 13),
      ieee_float_spect::single_precision().to_type(),
      // generates the correct value, but remains wrapped in a typecast
      // pointer_typet(u64, sizeof(void *) * CHAR_BIT),
      vector_typet(size_type(), u8, size),
      vector_typet(size_type(), u64, size),
      complex_typet(s16),
      complex_typet(u64)};

    THEN("byte_extract lowering yields the expected value")
    {
      for(const auto &endianness :
          {ID_byte_extract_little_endian, ID_byte_extract_big_endian})
      {
        for(const auto &t1 : types)
        {
          std::ostringstream oss;
          for(int i = 0; i < 64; ++i)
          {
            std::string bits = integer2binary(i, 8);
            std::reverse(bits.begin(), bits.end());
            oss << bits;
          }

          const auto type_bits = pointer_offset_bits(t1, ns);
          REQUIRE(type_bits);
          const auto type_bits_int = numeric_cast_v<std::size_t>(*type_bits);
          REQUIRE(type_bits_int <= oss.str().size());
          const auto s = bits2expr(
            oss.str().substr(0, type_bits_int),
            t1,
            endianness == ID_byte_extract_little_endian,
            ns);
          REQUIRE(s.has_value());

          for(const auto &t2 : types)
          {
            oss.str("");
            for(int i = 2; i < 64; ++i)
            {
              std::string bits = integer2binary(i, 8);
              std::reverse(bits.begin(), bits.end());
              oss << bits;
            }

            const auto type_bits_2 = pointer_offset_bits(t2, ns);
            REQUIRE(type_bits_2);

            // for now only extract within bounds
            if(*type_bits_2 + bitst{16} > *type_bits)
              continue;

            const auto type_bits_2_int =
              numeric_cast_v<std::size_t>(*type_bits_2);
            REQUIRE(type_bits_2_int <= oss.str().size());
            const auto r = bits2expr(
              oss.str().substr(0, type_bits_2_int),
              t2,
              endianness == ID_byte_extract_little_endian,
              ns);
            REQUIRE(r.has_value());

            const byte_extract_exprt be(
              endianness,
              *s,
              from_integer(2, c_index_type()),
              config.ansi_c.char_width,
              t2);

            INFO(
              "extract " + t2.pretty() + " from " + t1.pretty() + " (" +
              id2string(endianness) + ")");
            const exprt lower_be = lower_byte_extract(be, ns);
            const exprt lower_be_s = simplify_expr(lower_be, ns);

            REQUIRE(!has_subexpr(lower_be, ID_byte_extract_little_endian));
            REQUIRE(!has_subexpr(lower_be, ID_byte_extract_big_endian));
            REQUIRE(lower_be.type() == be.type());
            CHECK(lower_be == *r);
            CHECK(lower_be_s == *r);
          }
        }
      }
    }
  }
}

SCENARIO("byte_update_lowering", "[core][util][lowering][byte_update]")
{
  // this test does require a proper architecture to be set so that byte extract
  // uses adequate endianness
  cmdlinet cmdline;
  config.set(cmdline);

  const namespacet &ns = empty_namespace;

  GIVEN("A byte_update of a POD")
  {
    const exprt deadbeef = from_integer(0xdeadbeef, unsignedbv_typet(32));
    const byte_update_exprt bu1(
      ID_byte_update_little_endian,
      deadbeef,
      from_integer(1, c_index_type()),
      from_integer(0x42, unsignedbv_typet(8)),
      config.ansi_c.char_width);

    THEN("byte_update lowering yields the expected value")
    {
      const exprt lower_bu1 = lower_byte_operators(bu1, ns);
      const exprt lower_bu1_s = simplify_expr(lower_bu1, ns);

      REQUIRE(!has_subexpr(lower_bu1, ID_byte_extract_little_endian));
      REQUIRE(!has_subexpr(lower_bu1, ID_byte_update_little_endian));
      REQUIRE(lower_bu1.type() == bu1.type());
      REQUIRE(lower_bu1_s == from_integer(0xdead42ef, unsignedbv_typet(32)));

      byte_update_exprt bu2 = bu1;
      bu2.id(ID_byte_update_big_endian);
      const exprt lower_bu2 = lower_byte_operators(bu2, ns);
      const exprt lower_bu2_s = simplify_expr(lower_bu2, ns);

      REQUIRE(!has_subexpr(lower_bu2, ID_byte_extract_big_endian));
      REQUIRE(!has_subexpr(lower_bu2, ID_byte_update_big_endian));
      REQUIRE(lower_bu2.type() == bu2.type());
      REQUIRE(lower_bu2_s == from_integer(0xde42beef, unsignedbv_typet(32)));
    }
  }

  GIVEN("A collection of types")
  {
    unsignedbv_typet u8(8);
    signedbv_typet s8(8);
    unsignedbv_typet u16(16);
    signedbv_typet s16(16);
    unsignedbv_typet u32(32);
    signedbv_typet s32(32);
    unsignedbv_typet u64(64);
    signedbv_typet s64(64);

    constant_exprt size = from_integer(8, size_type());

    std::vector<typet> types = {
      struct_typet({{"comp1", u16}, {"comp2", u16}}),
      struct_typet({{"comp1", u32}, {"comp2", u64}}),
      struct_typet(
        {{"comp1", u32},
         {"compX", c_bit_field_typet(u8, 4)},
         {"pad", c_bit_field_typet(u8, 4)},
         {"comp2", u8}}),
      union_typet({{"compA", u32}, {"compB", u64}}),
      c_enum_typet(u16),
      c_enum_typet(unsignedbv_typet(128)),
      array_typet(u8, size),
      array_typet(s32, size),
      array_typet(u64, size),
      array_typet{bv_typet{1}, from_integer(128, size_type())},
      array_typet{bv_typet{3}, from_integer(40, size_type())},
      array_typet{bv_typet{12}, from_integer(10, size_type())},
      // arrays of arrays whose elements are not whole bytes either, the last
      // one not filling its last byte
      array_typet{
        array_typet{bv_typet{3}, from_integer(2, size_type())},
        from_integer(20, size_type())},
      array_typet{
        array_typet{bv_typet{1}, from_integer(2, size_type())},
        from_integer(2, size_type())},
      unsignedbv_typet(24),
      unsignedbv_typet(128),
      signedbv_typet(24),
      signedbv_typet(128),
      // widths that are not a multiple of the byte size: the bits at the
      // lowest address are the least significant bits of a byte on
      // little-endian targets, and the most significant ones on big-endian
      // targets
      c_bit_field_typet(u8, 5),
      c_bit_field_typet(u32, 13),
      ieee_float_spect::single_precision().to_type(),
      // generates the correct value, but remains wrapped in a typecast
      // pointer_typet(u64, sizeof(void *) * CHAR_BIT),
      vector_typet(size_type(), u8, size),
      vector_typet(size_type(), u64, size),
      // complex_typet(s16),
      // complex_typet(u64)
    };

    THEN("byte_update lowering yields the expected value")
    {
      for(const auto &endianness :
          {ID_byte_update_little_endian, ID_byte_update_big_endian})
      {
        for(const auto &t1 : types)
        {
          std::ostringstream oss;
          for(int i = 0; i < 64; ++i)
          {
            std::string bits = integer2binary(i, 8);
            std::reverse(bits.begin(), bits.end());
            oss << bits;
          }

          const auto type_bits = pointer_offset_bits(t1, ns);
          REQUIRE(type_bits);
          const auto type_bits_int = numeric_cast_v<std::size_t>(*type_bits);
          REQUIRE(type_bits_int <= oss.str().size());
          const std::string s_string = oss.str().substr(0, type_bits_int);
          const auto s = bits2expr(
            s_string, t1, endianness == ID_byte_update_little_endian, ns);
          REQUIRE(s.has_value());

          for(const auto &t2 : types)
          {
            oss.str("");
            for(int i = 64; i < 128; ++i)
            {
              std::string bits = integer2binary(i, 8);
              std::reverse(bits.begin(), bits.end());
              oss << bits;
            }

            const auto type_bits_2 = pointer_offset_bits(t2, ns);
            REQUIRE(type_bits_2);

            // for now only update within bounds
            if(*type_bits_2 + bitst{16} > *type_bits)
              continue;

            const auto type_bits_2_int =
              numeric_cast_v<std::size_t>(*type_bits_2);
            REQUIRE(type_bits_2_int <= oss.str().size());
            const std::string u_string = oss.str().substr(0, type_bits_2_int);
            const auto u = bits2expr(
              u_string, t2, endianness == ID_byte_update_little_endian, ns);
            REQUIRE(u.has_value());

            std::string r_string = s_string;
            r_string.replace(16, u_string.size(), u_string);
            const auto r = bits2expr(
              r_string, t1, endianness == ID_byte_update_little_endian, ns);
            REQUIRE(r.has_value());

            const byte_update_exprt bu(
              endianness,
              *s,
              from_integer(2, c_index_type()),
              *u,
              config.ansi_c.char_width);

            INFO(
              "update " + t1.pretty() + " with " + t2.pretty() + " (" +
              id2string(endianness) + ")");
            const exprt lower_bu = lower_byte_operators(bu, ns);
            const exprt lower_bu_s = simplify_expr(lower_bu, ns);

            REQUIRE(!has_subexpr(lower_bu, endianness));
            REQUIRE(!has_subexpr(lower_bu, ID_byte_extract_big_endian));
            REQUIRE(!has_subexpr(lower_bu, ID_byte_extract_little_endian));
            REQUIRE(lower_bu.type() == bu.type());
            CHECK(lower_bu == *r);
            CHECK(lower_bu_s == *r);
          }
        }
      }
    }
  }
}

TEST_CASE(
  "byte extract with arrays of elements that are not whole bytes",
  "[core][util][lowering][byte_extract]")
{
  cmdlinet cmdline;
  config.set(cmdline);
  const namespacet &ns = empty_namespace;
  const bv_typet bv3{3};
  const unsignedbv_typet u8{8};

  // an array of 3-bit elements, element i at bits 3 * i to 3 * i + 2
  const auto bit_array = [&bv3](std::size_t size, std::size_t index)
  {
    exprt::operandst elements{size, from_integer(0, bv3)};
    elements[index] = from_integer(7, bv3);
    return array_exprt{
      std::move(elements), array_typet{bv3, from_integer(size, size_type())}};
  };
  const auto extract =
    [&](irep_idt id, const exprt &op, std::size_t offset, const typet &type)
  {
    const byte_extract_exprt be{
      id, op, from_integer(offset, c_index_type()), 8, type};
    const exprt lowered = simplify_expr(lower_byte_extract(be, ns), ns);
    REQUIRE(!has_subexpr(lowered, ID_byte_extract_little_endian));
    REQUIRE(!has_subexpr(lowered, ID_byte_extract_big_endian));
    // where the simplifier can evaluate the byte extract, it must agree
    const exprt simplified = simplify_expr(be, ns);
    if(
      !has_subexpr(simplified, ID_byte_extract_little_endian) &&
      !has_subexpr(simplified, ID_byte_extract_big_endian))
    {
      CHECK(simplified == lowered);
    }
    return lowered;
  };
  const irep_idt little = ID_byte_extract_little_endian;
  const irep_idt big = ID_byte_extract_big_endian;

  SECTION("an element that straddles a byte")
  {
    // element 5 is bits 15 to 17: the last bit of byte 1 and the first two
    // bits of byte 2, which are the least significant ones with
    // little-endian and the most significant ones with big-endian byte order
    const array_exprt array = bit_array(8, 5);
    CHECK(extract(little, array, 1, u8) == from_integer(0x80, u8));
    CHECK(extract(little, array, 2, u8) == from_integer(0x03, u8));
    CHECK(extract(big, array, 1, u8) == from_integer(0x01, u8));
    CHECK(extract(big, array, 2, u8) == from_integer(0xC0, u8));
  }

  SECTION("a partial last byte")
  {
    // 5 elements are 15 bits: the last bit of byte 1 is padding
    const array_exprt array = bit_array(5, 4);
    CHECK(extract(little, array, 1, u8) == from_integer(0x70, u8));
    CHECK(extract(big, array, 1, u8) == from_integer(0x0E, u8));
  }

  SECTION("an offset past the end")
  {
    const symbol_exprt array{
      "array", array_typet{bv3, from_integer(8, size_type())}};
    for(const irep_idt &id : {little, big})
    {
      const byte_extract_exprt be{
        id, array, from_integer(4, c_index_type()), 8, u8};
      const exprt lowered = lower_byte_extract(be, ns);
      CHECK(!has_subexpr(lowered, ID_byte_extract_little_endian));
      CHECK(!has_subexpr(lowered, ID_byte_extract_big_endian));
    }
  }

  SECTION("extracting an array whose elements straddle a byte")
  {
    // element 2 is bits 6 to 8
    const array_typet type{bv3, from_integer(5, size_type())};
    const constant_exprt value = from_integer(0x0100, unsignedbv_typet{16});
    const exprt little_result = extract(little, value, 0, type);
    REQUIRE(little_result.id() == ID_array);
    CHECK(little_result.operands()[2] == from_integer(4, bv3));
    const exprt big_result = extract(big, value, 0, type);
    REQUIRE(big_result.id() == ID_array);
    CHECK(big_result.operands()[2] == from_integer(2, bv3));
  }
}

TEST_CASE(
  "byte operators with Booleans and arrays of Booleans",
  "[core][util][lowering][byte_extract][byte_update]")
{
  cmdlinet cmdline;
  config.set(cmdline);
  const namespacet &ns = empty_namespace;
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  // Booleans have a width, but no size in bytes (size_of_expr fails for them).
  // Check that the lowering of a byte operator is equivalent to the bit-level
  // encoding of the byte operator by boolbvt, for all values of the operands
  // that satisfy the assumption.
  const auto equivalent = [&](
                            const exprt &expr,
                            const exprt &lowered,
                            const exprt &assumption = true_exprt{})
  {
    REQUIRE(!has_subexpr(lowered, ID_byte_update_little_endian));
    REQUIRE(!has_subexpr(lowered, ID_byte_update_big_endian));
    REQUIRE(!has_subexpr(lowered, ID_byte_extract_little_endian));
    REQUIRE(!has_subexpr(lowered, ID_byte_extract_big_endian));
    REQUIRE(lowered.type() == expr.type());

    satcheckt satcheck{message_handler};
    boolbvt boolbv{ns, satcheck, message_handler};
    boolbv << assumption;
    boolbv << notequal_exprt{expr, lowered};
    return boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE;
  };
  const auto check_update =
    [&](const typet &op_type, std::size_t offset, const typet &value_type)
  {
    for(const irep_idt &id :
        {ID_byte_update_little_endian, ID_byte_update_big_endian})
    {
      INFO(
        "update " + op_type.pretty() + " at offset " + std::to_string(offset) +
        " with " + value_type.pretty() + " (" + id2string(id) + ")");
      const byte_update_exprt bu{
        id,
        symbol_exprt{"op", op_type},
        from_integer(offset, c_index_type()),
        symbol_exprt{"value", value_type},
        8};
      CHECK(equivalent(bu, lower_byte_update(bu, ns)));
    }
  };
  const auto check_extract =
    [&](const typet &op_type, std::size_t offset, const typet &type)
  {
    for(const irep_idt &id :
        {ID_byte_extract_little_endian, ID_byte_extract_big_endian})
    {
      INFO(
        "extract " + type.pretty() + " from " + op_type.pretty() +
        " at offset " + std::to_string(offset) + " (" + id2string(id) + ")");
      const byte_extract_exprt be{
        id,
        symbol_exprt{"op", op_type},
        from_integer(offset, c_index_type()),
        8,
        type};
      CHECK(equivalent(be, lower_byte_extract(be, ns)));
    }
  };

  const unsignedbv_typet u8{8};
  const unsignedbv_typet u16{16};
  const bool_typet bool_type;
  const auto array_of = [](const typet &element_type, std::size_t size)
  { return array_typet{element_type, from_integer(size, size_type())}; };

  SECTION("Booleans and arrays of Booleans as update values")
  {
    check_update(u16, 1, bool_type);
    check_update(u16, 1, array_of(bool_type, 3));
    check_update(u16, 0, array_of(array_of(bool_type, 2), 2));
    check_update(u16, 1, array_of(array_of(bool_type, 2), 2));
    check_update(u16, 0, array_of(bool_type, 16));
  }

  SECTION("arrays of Booleans as the updated object")
  {
    check_update(array_of(bool_type, 16), 1, u8);
    check_update(array_of(bool_type, 16), 0, u16);
    check_update(array_of(bool_type, 16), 1, array_of(bool_type, 3));
    check_update(array_of(array_of(bool_type, 8), 2), 1, u8);
    check_update(array_of(array_of(bool_type, 2), 2), 0, bool_type);
  }

  SECTION("Booleans and structs with Boolean members as the updated object")
  {
    // An offset that is not constant. boolbvt ignores updates at negative
    // offsets, and the lowering of updates of bit-vectors multiplies the offset
    // by the byte size, so only compare for small, non-negative offsets.
    const symbol_exprt offset{"offset", c_index_type()};
    const auto offset_at_most = [&](std::size_t max_offset)
    {
      return and_exprt{
        binary_relation_exprt{offset, ID_ge, from_integer(0, offset.type())},
        binary_relation_exprt{
          offset, ID_le, from_integer(max_offset, offset.type())}};
    };

    // boolbvt does not convert byte updates of Boolean type, so compare with
    // the update of an array of one Boolean, which has the same layout: the
    // Boolean takes up the first bit of its byte
    const array_typet one_bool = array_of(bool_type, 1);
    const symbol_exprt op{"op", bool_type};
    for(const typet &value_type :
        {typet{bool_type},
         typet{u8},
         typet{u16},
         typet{array_of(bool_type, 3)},
         typet{c_bit_field_typet{u8, 5}}})
    {
      const symbol_exprt value{"value", value_type};
      for(const irep_idt &id :
          {ID_byte_update_little_endian, ID_byte_update_big_endian})
      {
        INFO(
          "update Boolean with " + value_type.pretty() + " (" + id2string(id) +
          ")");
        for(const exprt &update_offset :
            {exprt{from_integer(0, offset.type())},
             exprt{from_integer(1, offset.type())},
             exprt{offset}})
        {
          const byte_update_exprt bu{id, op, update_offset, value, 8};
          const byte_update_exprt array_bu{
            id, array_exprt{{op}, one_bool}, update_offset, value, 8};
          CHECK(equivalent(
            index_exprt{array_bu, from_integer(0, one_bool.index_type())},
            lower_byte_update(bu, ns),
            offset_at_most(2)));
        }
      }
    }

    // Booleans as struct members, as the C front end lays them out, and
    // arrays of such structs
    const struct_typet bools{
      {{"x", bool_type}, {"y", bool_type}, {"pad", bv_typet{6}}}};
    const struct_typet bools_and_byte{
      {{"x", bool_type}, {"y", bool_type}, {"pad", bv_typet{6}}, {"z", u8}}};
    check_update(bools, 0, u8);
    check_update(bools, 0, bool_type);
    check_update(bools, 0, array_of(bool_type, 3));
    for(const auto &op_type_and_max_offset :
        {std::pair<typet, std::size_t>{bools, 1},
         std::pair<typet, std::size_t>{bools_and_byte, 2},
         std::pair<typet, std::size_t>{array_of(bools_and_byte, 2), 4}})
    {
      for(const irep_idt &id :
          {ID_byte_update_little_endian, ID_byte_update_big_endian})
      {
        INFO(
          "update " + op_type_and_max_offset.first.pretty() +
          " at an offset that is not constant (" + id2string(id) + ")");
        const byte_update_exprt bu{
          id,
          symbol_exprt{"op", op_type_and_max_offset.first},
          offset,
          symbol_exprt{"value", u8},
          8};
        CHECK(equivalent(
          bu,
          lower_byte_update(bu, ns),
          offset_at_most(op_type_and_max_offset.second)));
      }
    }

    // a _Bool bit-field has the same layout as a Boolean
    const c_bit_field_typet bool_bit_field{c_bool_typet{8}, 1};
    check_update(bool_bit_field, 0, u8);
    check_update(bool_bit_field, 0, bool_type);
    check_update(bool_bit_field, 1, u8);
  }

  SECTION("extracting arrays of Booleans and bytes from them")
  {
    check_extract(u16, 1, array_of(bool_type, 3));
    check_extract(u16, 0, array_of(array_of(bool_type, 2), 2));
    check_extract(array_of(bool_type, 16), 1, u8);
    check_extract(array_of(array_of(bool_type, 2), 8), 1, u8);
  }

  SECTION("extracting a Boolean")
  {
    // boolbvt does not convert byte extracts of Boolean type, so compare with
    // the first bit of the byte: the least significant one on little-endian
    // targets and the most significant one on big-endian targets
    const symbol_exprt x{"op", u16};
    const byte_extract_exprt x_little{
      ID_byte_extract_little_endian,
      x,
      from_integer(1, c_index_type()),
      8,
      bool_type};
    CHECK(equivalent(extractbit_exprt{x, 8}, lower_byte_extract(x_little, ns)));
    const byte_extract_exprt x_big{
      ID_byte_extract_big_endian,
      x,
      from_integer(1, c_index_type()),
      8,
      bool_type};
    CHECK(equivalent(extractbit_exprt{x, 7}, lower_byte_extract(x_big, ns)));

    const array_typet bool_array = array_of(bool_type, 16);
    const symbol_exprt a{"op", bool_array};
    const index_exprt a8{a, from_integer(8, bool_array.index_type())};
    for(const irep_idt &id :
        {ID_byte_extract_little_endian, ID_byte_extract_big_endian})
    {
      const byte_extract_exprt be{
        id, a, from_integer(1, c_index_type()), 8, bool_type};
      CHECK(equivalent(a8, lower_byte_extract(be, ns)));
    }
  }
}
