/*******************************************************************\

Module: Unit tests of the expression simplifier

Author: Michael Tautschnig

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/cmdline.h>
#include <util/config.h>
#include <util/ieee_float.h>
#include <util/mathematical_expr.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/pointer_predicates.h>
#include <util/simplify_expr.h>
#include <util/simplify_utils.h>
#include <util/std_expr.h>
#include <util/string_expr.h>
#include <util/symbol_table.h>

#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

TEST_CASE("Simplify pointer_offset(address of array index)", "[core][util]")
{
  config.set_arch("none");

  array_typet array_type(char_type(), from_integer(2, size_type()));
  symbol_exprt array("A", array_type);
  index_exprt index(array, from_integer(1, c_index_type()));
  address_of_exprt address_of(index);

  exprt p_o=pointer_offset(address_of);

  exprt simp = simplify_expr(p_o, empty_namespace);

  REQUIRE(simp.is_constant());
  const mp_integer offset_value =
    numeric_cast_v<mp_integer>(to_constant_expr(simp));
  REQUIRE(offset_value==1);
}

TEST_CASE("Simplify byte extract", "[core][util]")
{
  // this test does require a proper architecture to be set so that byte extract
  // uses adequate endianness
  cmdlinet cmdline;
  config.set(cmdline);

  // byte-extracting type T at offset 0 from an object of type T yields the
  // object
  symbol_exprt s("foo", size_type());
  byte_extract_exprt be =
    make_byte_extract(s, from_integer(0, c_index_type()), size_type());

  exprt simp = simplify_expr(be, empty_namespace);

  REQUIRE(simp == s);
}

TEST_CASE("expr2bits and bits2expr respect bit order", "[core][util]")
{
  const namespacet &ns = empty_namespace;

  exprt deadbeef = from_integer(0xdeadbeef, unsignedbv_typet(32));

  const auto le = expr2bits(deadbeef, true, ns);
  REQUIRE(le.has_value());
  REQUIRE(le->size() == 32);

  const auto should_be_deadbeef1 =
    bits2expr(*le, unsignedbv_typet(32), true, ns);
  REQUIRE(deadbeef == *should_be_deadbeef1);

  const auto be = expr2bits(deadbeef, false, ns);
  REQUIRE(be.has_value());
  REQUIRE(be->size() == 32);

  const auto should_be_deadbeef2 =
    bits2expr(*be, unsignedbv_typet(32), false, ns);
  REQUIRE(deadbeef == *should_be_deadbeef2);

  c_bit_field_typet four_bits{unsignedbv_typet{8}, 4};
  struct_typet st{{{"s", unsignedbv_typet{16}},
                   {"bf1", four_bits},
                   {"bf2", four_bits},
                   {"b", unsignedbv_typet{8}}}};

  const auto fill_struct_le = bits2expr(*le, st, true, ns);
  REQUIRE(fill_struct_le.has_value());
  REQUIRE(
    to_struct_expr(*fill_struct_le).operands()[1] ==
    from_integer(0xd, four_bits));
  REQUIRE(
    to_struct_expr(*fill_struct_le).operands()[2] ==
    from_integer(0xa, four_bits));

  const auto fill_struct_be = bits2expr(*be, st, false, ns);
  REQUIRE(fill_struct_be.has_value());
  REQUIRE(
    to_struct_expr(*fill_struct_be).operands()[1] ==
    from_integer(0xb, four_bits));
  REQUIRE(
    to_struct_expr(*fill_struct_be).operands()[2] ==
    from_integer(0xe, four_bits));
}

TEST_CASE("Simplify floor_mod", "[core][util]")
{
  const signedbv_typet s8(8);
  auto c = [&](int i) { return from_integer(i, s8); };

  // the result has the sign of the divisor
  auto check = [&](int a, int b, int expected)
  {
    exprt e = floor_mod_exprt{c(a), c(b)};
    bool unmodified = simplify(e, empty_namespace);
    REQUIRE(!unmodified);
    REQUIRE(e == c(expected));
  };

  check(7, 3, 1);
  check(-7, 3, 2);
  check(7, -3, -2);
  check(-7, -3, -1);
  check(6, -3, 0);
  check(0, -3, 0);
  check(5, 1, 0);

  // mathematical integers
  const typet int_type{ID_integer};
  exprt e =
    floor_mod_exprt{from_integer(-7, int_type), from_integer(3, int_type)};
  REQUIRE(!simplify(e, empty_namespace));
  REQUIRE(e == from_integer(2, int_type));

  exprt negative_divisor =
    floor_mod_exprt{from_integer(7, int_type), from_integer(-3, int_type)};
  REQUIRE(!simplify(negative_divisor, empty_namespace));
  REQUIRE(negative_divisor == from_integer(-2, int_type));

  // division by zero is left alone
  exprt zero = floor_mod_exprt{c(7), c(0)};
  REQUIRE(simplify(zero, empty_namespace));

  // for unsigned operands and naturals, this is the truncating mod
  const unsignedbv_typet u8{8};
  exprt unsigned_constant =
    floor_mod_exprt{from_integer(250, u8), from_integer(7, u8)};
  REQUIRE(!simplify(unsigned_constant, empty_namespace));
  REQUIRE(unsigned_constant == from_integer(5, u8));

  const symbol_exprt x{"x", u8};
  exprt unsigned_symbol = floor_mod_exprt{x, from_integer(7, u8)};
  REQUIRE(!simplify(unsigned_symbol, empty_namespace));
  REQUIRE(unsigned_symbol == mod_exprt{x, from_integer(7, u8)});

  const typet nat_type{ID_natural};
  exprt natural =
    floor_mod_exprt{from_integer(7, nat_type), from_integer(3, nat_type)};
  REQUIRE(!simplify(natural, empty_namespace));
  REQUIRE(natural == from_integer(1, nat_type));
}

TEST_CASE("Simplify extractbit", "[core][util]")
{
  // this test does require a proper architecture to be set so that byte extract
  // uses adequate endianness
  const cmdlinet cmdline;
  config.set(cmdline);

  // binary: 1101 1110 1010 1101 1011 1110 1110 1111
  //         ^MSB                               LSB^
  //              bit23^                  bit4^
  // extractbit and extractbits use offsets with respect to the
  // least-significant bit, endianess does not impact them
  const exprt deadbeef = from_integer(0xdeadbeef, unsignedbv_typet(32));

  exprt eb1 = extractbit_exprt(deadbeef, 4);
  bool unmodified = simplify(eb1, empty_namespace);

  REQUIRE(!unmodified);
  REQUIRE(eb1 == false_exprt());

  exprt eb2 = extractbit_exprt(deadbeef, 23);
  unmodified = simplify(eb2, empty_namespace);

  REQUIRE(!unmodified);
  REQUIRE(eb2 == true_exprt());
}

TEST_CASE("Simplify extractbits", "[core][util]")
{
  // this test does require a proper architecture to be set so that byte extract
  // uses adequate endianness
  const cmdlinet cmdline;
  config.set(cmdline);

  const exprt deadbeef = from_integer(0xdeadbeef, unsignedbv_typet(32));

  exprt eb = extractbits_exprt(deadbeef, 8, unsignedbv_typet(8));
  bool unmodified = simplify(eb, empty_namespace);

  REQUIRE(!unmodified);
  REQUIRE(eb == from_integer(0xbe, unsignedbv_typet(8)));
}

TEST_CASE("Simplify shift", "[core][util]")
{
  const namespacet &ns = empty_namespace;

  REQUIRE(
    simplify_expr(shl_exprt(from_integer(5, signedbv_typet(8)), 1), ns) ==
    from_integer(10, signedbv_typet(8)));

  REQUIRE(
    simplify_expr(ashr_exprt(from_integer(5, signedbv_typet(8)), 1), ns) ==
    from_integer(2, signedbv_typet(8)));

  REQUIRE(
    simplify_expr(lshr_exprt(from_integer(5, unsignedbv_typet(8)), 1), ns) ==
    from_integer(2, unsignedbv_typet(8)));

  REQUIRE(
    simplify_expr(ashr_exprt(from_integer(-4, signedbv_typet(8)), 1), ns) ==
    from_integer(-2, signedbv_typet(8)));

  REQUIRE(
    simplify_expr(lshr_exprt(from_integer(-4, signedbv_typet(8)), 1), ns) ==
    from_integer(126, signedbv_typet(8)));
}

TEST_CASE("Simplify dynamic object comparison", "[core][util]")
{
  const namespacet &ns = empty_namespace;

  dynamic_object_exprt dynamic_object(signedbv_typet(8));
  dynamic_object.set_instance(1);

  address_of_exprt address_of_dynamic_object(dynamic_object);

  equal_exprt compare_null(
    address_of_dynamic_object,
    null_pointer_exprt(to_pointer_type(address_of_dynamic_object.type())));
  REQUIRE(simplify_expr(compare_null, ns) == false_exprt());

  typecast_exprt cast_address(
    address_of_dynamic_object, pointer_type(signedbv_typet(16)));

  equal_exprt compare_null_through_cast(
    cast_address, null_pointer_exprt(to_pointer_type(cast_address.type())));
  REQUIRE(simplify_expr(compare_null_through_cast, ns) == false_exprt());

  dynamic_object_exprt other_dynamic_object(signedbv_typet(8));
  other_dynamic_object.set_instance(2);
  address_of_exprt address_of_other_dynamic_object(other_dynamic_object);

  equal_exprt compare_pointer_objects(
    pointer_object(address_of_dynamic_object),
    pointer_object(address_of_other_dynamic_object));

  REQUIRE(simplify_expr(compare_pointer_objects, ns) == false_exprt());

  symbol_exprt s{"foo", signedbv_typet{8}};
  address_of_exprt address_of_symbol{s};

  equal_exprt compare_symbol_dynamic{address_of_dynamic_object,
                                     address_of_symbol};

  REQUIRE(simplify_expr(compare_symbol_dynamic, ns) == false_exprt{});
}

TEST_CASE("Simplify pointer_object equality", "[core][util]")
{
  // this test requires a proper architecture to be set up so that pointers have
  // a width
  const cmdlinet cmdline;
  config.set(cmdline);

  exprt p_o_void =
    pointer_object(null_pointer_exprt{pointer_type(empty_typet{})});
  exprt p_o_int =
    pointer_object(null_pointer_exprt{pointer_type(signedbv_typet(32))});

  exprt simp = simplify_expr(equal_exprt{p_o_void, p_o_int}, empty_namespace);

  REQUIRE(simp == true);
}

TEST_CASE("Simplify cast from bool", "[core][util]")
{
  const namespacet &ns = empty_namespace;

  {
    // this checks that ((int)B)==1 turns into B
    exprt B = symbol_exprt("B", bool_typet());
    exprt comparison = equal_exprt(
      typecast_exprt(B, signedbv_typet(32)),
      from_integer(1, signedbv_typet(32)));

    exprt simp = simplify_expr(comparison, ns);

    REQUIRE(simp == B);
  }

  {
    // this checks that ((int)B)==0 turns into !B
    exprt B = symbol_exprt("B", bool_typet());
    exprt comparison = equal_exprt(
      typecast_exprt(B, signedbv_typet(32)),
      from_integer(0, signedbv_typet(32)));

    exprt simp = simplify_expr(comparison, ns);

    REQUIRE(simp == not_exprt(B));
  }

  {
    // this checks that ((int)B)!=1 turns into !B
    exprt B = symbol_exprt("B", bool_typet());
    exprt comparison = notequal_exprt(
      typecast_exprt(B, signedbv_typet(32)),
      from_integer(1, signedbv_typet(32)));

    exprt simp = simplify_expr(comparison, ns);

    REQUIRE(simp == not_exprt(B));
  }

  {
    // this checks that ((int)B)!=0 turns into B
    exprt B = symbol_exprt("B", bool_typet());
    exprt comparison = notequal_exprt(
      typecast_exprt(B, signedbv_typet(32)),
      from_integer(0, signedbv_typet(32)));

    exprt simp = simplify_expr(comparison, ns);

    REQUIRE(simp == B);
  }
}

TEST_CASE("Simplify cast of a pointer constant to an integer", "[core][util]")
{
  config.ansi_c.set_LP64();
  const namespacet &ns = empty_namespace;
  const pointer_typet pointer = pointer_type(char_type());
  const std::size_t width = pointer.get_width();
  // A pointer constant that holds an integer address, as goto-symex's shadow
  // memory builds when it replicates a byte over a pointer-typed object.
  const mp_integer value = 0x0303030303030303;
  const constant_exprt constant{integer2bvrep(value, width), pointer};

  SECTION("To an integer of the same width")
  {
    for(const typet &type :
        {typet{unsignedbv_typet{width}},
         typet{signedbv_typet{width}},
         typet{bv_typet{width}}})
    {
      const exprt simp = simplify_expr(typecast_exprt{constant, type}, ns);
      REQUIRE(simp.is_constant());
      REQUIRE(simp.type() == type);
      REQUIRE(to_constant_expr(simp).get_value() == constant.get_value());
    }
  }

  SECTION("The address of an object is not a constant")
  {
    const symbol_exprt x{"x", char_type()};
    const typecast_exprt cast{address_of_exprt{x}, unsignedbv_typet{width}};
    REQUIRE(simplify_expr(cast, ns) == cast);
  }
}

TEST_CASE("simplify_expr boolean expressions", "[core][util]")
{
  const namespacet &ns = empty_namespace;

  SECTION("Binary boolean operations")
  {
    struct test_entryt
    {
      exprt lhs;
      exprt rhs;
      exprt expected_value;
    };

    SECTION("AND")
    {
      std::vector<test_entryt> test_values = {
        {true_exprt(), true_exprt(), true_exprt()},
        {true_exprt(), false_exprt(), false_exprt()},
        {false_exprt(), true_exprt(), false_exprt()},
        {false_exprt(), false_exprt(), false_exprt()},
      };

      for(const auto &entry : test_values)
      {
        const exprt result = simplify_expr(and_exprt{entry.lhs, entry.rhs}, ns);
        REQUIRE(result == entry.expected_value);
      }
    }

    SECTION("OR")
    {
      std::vector<test_entryt> test_values = {
        {true_exprt(), true_exprt(), true_exprt()},
        {true_exprt(), false_exprt(), true_exprt()},
        {false_exprt(), true_exprt(), true_exprt()},
        {false_exprt(), false_exprt(), false_exprt()},
      };

      for(const auto &entry : test_values)
      {
        const exprt result = simplify_expr(or_exprt{entry.lhs, entry.rhs}, ns);
        REQUIRE(result == entry.expected_value);
      }
    }

    SECTION("Implies")
    {
      std::vector<test_entryt> test_values = {
        {true_exprt(), true_exprt(), true_exprt()},
        {true_exprt(), false_exprt(), false_exprt()},
        {false_exprt(), true_exprt(), true_exprt()},
        {false_exprt(), false_exprt(), true_exprt()},
      };

      for(const auto &entry : test_values)
      {
        const exprt result =
          simplify_expr(implies_exprt{entry.lhs, entry.rhs}, ns);
        REQUIRE(result == entry.expected_value);
      }
    }
  }
  SECTION("Not")
  {
    REQUIRE(simplify_expr(not_exprt{true_exprt()}, ns) == false_exprt());
    REQUIRE(simplify_expr(not_exprt{false_exprt()}, ns) == true_exprt());
  }
  SECTION("Nested boolean expressions")
  {
    INFO("((!true) || (false => false)) && true)")
    REQUIRE(
      simplify_expr(
        and_exprt{or_exprt{not_exprt{true_exprt{}},
                           implies_exprt{false_exprt{}, false_exprt{}}},
                  true_exprt{}},
        ns) == true_exprt{});
  }
  SECTION("Numeric comparisons")
  {
    struct test_entryt
    {
      irep_idt comparison;
      int lhs;
      int rhs;
      exprt expected;
    };

    std::vector<test_entryt> comparisons = {
      {ID_lt, -1, 1, true_exprt()},
      {ID_lt, 1, 1, false_exprt()},
      {ID_lt, 1, -1, false_exprt()},

      {ID_le, -1, 1, true_exprt()},
      {ID_le, 1, 1, true_exprt()},
      {ID_le, 1, -1, false_exprt()},

      {ID_ge, -1, 1, false_exprt()},
      {ID_ge, 1, 1, true_exprt()},
      {ID_ge, 1, -1, true_exprt()},

      {ID_gt, -1, 1, false_exprt()},
      {ID_gt, 1, 1, false_exprt()},
      {ID_gt, 1, -1, true_exprt()},
    };

    const auto binary_relation_from = [](const test_entryt &entry) {
      const signedbv_typet int_type(32);
      return binary_relation_exprt{from_integer(entry.lhs, int_type),
                                   entry.comparison,
                                   from_integer(entry.rhs, int_type)};
    };

    for(const test_entryt &test_entry : comparisons)
    {
      REQUIRE(
        simplify_expr(binary_relation_from(test_entry), ns) ==
        test_entry.expected);
    }
  }
}

TEST_CASE("Simplifying cast expressions", "[core][util]")
{
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  const auto short_type = signedbv_typet(16);
  const auto int_type = signedbv_typet(32);
  const auto long_type = signedbv_typet(64);
  array_typet array_type(int_type, from_integer(5, int_type));

  symbolt a_symbol{"a", array_type, irep_idt{}};
  a_symbol.base_name = "a";
  a_symbol.is_lvalue = true;
  symbol_table.add(a_symbol);

  symbolt i_symbol{"i", int_type, irep_idt{}};
  i_symbol.base_name = "i";
  i_symbol.is_lvalue = true;
  symbol_table.add(i_symbol);

  config.set_arch("none");

  SECTION("Simplifying a[(signed long int)0]")
  {
    // a[(signed long int)0]
    index_exprt expr{symbol_exprt{"a", array_type},
                     typecast_exprt{from_integer(0, int_type), long_type}};
    // cast is applied on the constant
    const auto simplified_expr = simplify_expr(expr, ns);
    REQUIRE(
      simplified_expr ==
      index_exprt{symbol_exprt{"a", array_type}, from_integer(0, long_type)});
  }
  SECTION("Simplifying a[(signed long int)i]")
  {
    // a[(signed long int)0]
    index_exprt expr{symbol_exprt{"a", array_type},
                     typecast_exprt{i_symbol.symbol_expr(), long_type}};
    // Cast is not removed as up casting a symbol
    const auto simplified_expr = simplify_expr(expr, ns);
    REQUIRE(simplified_expr == expr);
  }
  SECTION("Simplifying a[(signed int)i]")
  {
    // a[(signed int)i]
    index_exprt expr{symbol_exprt{"a", array_type},
                     typecast_exprt{i_symbol.symbol_expr(), int_type}};

    const auto simplified_expr = simplify_expr(expr, ns);
    REQUIRE(
      simplified_expr ==
      index_exprt{symbol_exprt{"a", array_type}, i_symbol.symbol_expr()});
  }
  SECTION("Simplifying a[(signed short)0]")
  {
    // a[(signed short)0]
    index_exprt expr{symbol_exprt{"a", array_type},
                     typecast_exprt{from_integer(0, int_type), short_type}};

    // Can be simplified as the number is a constant
    const auto simplified_expr = simplify_expr(expr, ns);
    REQUIRE(
      simplified_expr ==
      index_exprt{symbol_exprt{"a", array_type}, from_integer(0, short_type)});
  }
  SECTION("Simplifying a[(signed short)i]")
  {
    // a[(signed short)i]
    index_exprt expr{symbol_exprt{"a", array_type},
                     typecast_exprt{i_symbol.symbol_expr(), short_type}};

    // No simplification as the cast may have an effect
    const auto simplified_expr = simplify_expr(expr, ns);
    REQUIRE(simplified_expr == expr);
  }

  SECTION("Simplifying (unsigned)(B ? 4 : 5) > 3")
  {
    signedbv_typet sbv{4};
    unsignedbv_typet ubv{4};

    symbol_exprt b{"B", bool_typet{}};
    if_exprt if_b{b, from_integer(4, sbv), from_integer(5, sbv)};

    binary_relation_exprt comparison_gt{
      typecast_exprt{if_b, ubv}, ID_gt, from_integer(3, ubv)};
    exprt simp = simplify_expr(comparison_gt, ns);

    REQUIRE(simp == true_exprt{});
  }
}

TEST_CASE("Simplify bitor", "[core][util]")
{
  SECTION("Simplification for raw bitvector")
  {
    bv_typet bv{4};
    constant_exprt zero = from_integer(0, bv);
    symbol_exprt b{"B", bv};

    REQUIRE(simplify_expr(bitor_exprt{b, zero}, empty_namespace) == b);
  }
}

TEST_CASE("Simplify inequality", "[core][util]")
{
  {
    // This checks that 3 < (B ? 4 : 5) simplifies to true, just like (B ? 4 :
    // 5) > 3 simplifies to true.
    signedbv_typet sbv{4};
    symbol_exprt b{"B", bool_typet{}};
    if_exprt if_b{b, from_integer(4, sbv), from_integer(5, sbv)};

    binary_relation_exprt comparison_gt{if_b, ID_gt, from_integer(3, sbv)};
    exprt simp = simplify_expr(comparison_gt, empty_namespace);

    REQUIRE(simp == true_exprt{});

    binary_relation_exprt comparison_lt{from_integer(3, sbv), ID_lt, if_b};
    simp = simplify_expr(comparison_lt, empty_namespace);

    REQUIRE(simp == true_exprt{});
  }
}

TEST_CASE("Simplify bitxor", "[core][util]")
{
  config.set_arch("none");

  SECTION("Simplification for c_bool")
  {
    constant_exprt false_c_bool = from_integer(0, c_bool_type());

    REQUIRE(
      simplify_expr(
        bitxor_exprt{false_c_bool, false_c_bool}, empty_namespace) ==
      false_c_bool);
  }
}

TEST_CASE("Simplify power", "[core][util]")
{
  SECTION("Simplification for power")
  {
    symbol_exprt a{"a", integer_typet{}};

    REQUIRE(
      simplify_expr(
        power_exprt{a, from_integer(1, integer_typet{})}, empty_namespace) ==
      a);
  }
}

TEST_CASE("Simplify pointer cast of pointer arithmetic", "[core][util]")
{
  config.set_arch("none");

  SECTION("Same element size: (char*)(unsigned_char_ptr + 1)")
  {
    // (char*)(ptr + 1) where ptr is unsigned char* should push the cast inside
    auto uchar_ptr_type = pointer_type(unsigned_char_type());
    auto char_ptr_type = pointer_type(signed_char_type());
    symbol_exprt ptr{"ptr", uchar_ptr_type};
    plus_exprt ptr_plus_1{ptr, from_integer(1, pointer_diff_type())};
    typecast_exprt cast{ptr_plus_1, char_ptr_type};

    exprt result = simplify_expr(cast, empty_namespace);

    // Expected: (char*)ptr + 1
    plus_exprt expected{
      typecast_exprt{ptr, char_ptr_type}, from_integer(1, pointer_diff_type())};
    REQUIRE(result == expected);
  }

  SECTION("Element size ratio 4: (char*)(int_ptr + 1)")
  {
    // (char*)(ptr + 1) where ptr is int* should scale offset by 4
    auto int_ptr_type = pointer_type(signed_int_type());
    auto char_ptr_type = pointer_type(signed_char_type());
    symbol_exprt ptr{"ptr", int_ptr_type};
    plus_exprt ptr_plus_1{ptr, from_integer(1, pointer_diff_type())};
    typecast_exprt cast{ptr_plus_1, char_ptr_type};

    exprt result = simplify_expr(cast, empty_namespace);

    // Expected: (char*)ptr + 4
    plus_exprt expected{
      typecast_exprt{ptr, char_ptr_type}, from_integer(4, pointer_diff_type())};
    REQUIRE(result == expected);
  }
}

TEST_CASE("Simplify quantifier", "[core][util]")
{
  const namespacet &ns = empty_namespace;

  SECTION("Simplification for exists")
  {
    symbol_exprt a{"a", integer_typet{}};

    REQUIRE(simplify_expr(exists_exprt{a, false_exprt{}}, ns) == false_exprt{});

    REQUIRE(simplify_expr(exists_exprt{a, true_exprt{}}, ns) == true_exprt{});
  }

  SECTION("Simplification for forall")
  {
    symbol_exprt a{"a", integer_typet{}};

    REQUIRE(simplify_expr(forall_exprt{a, false_exprt{}}, ns) == false_exprt{});

    REQUIRE(simplify_expr(forall_exprt{a, true_exprt{}}, ns) == true_exprt{});
  }
}

TEST_CASE("Simplify all-zero constant in bitand", "[core][util]")
{
  const unsignedbv_typet u8{8};
  const symbol_exprt x{"x", u8};
  const auto zero = from_integer(0, u8);
  const bitand_exprt band{x, zero};
  REQUIRE(simplify_expr(band, empty_namespace) == zero);
}

TEST_CASE("Simplify all-ones constant in bitor", "[core][util]")
{
  const unsignedbv_typet u8{8};
  const symbol_exprt x{"x", u8};
  const auto ones = from_integer(255, u8);
  const bitor_exprt bor{x, ones};
  REQUIRE(simplify_expr(bor, empty_namespace) == ones);
}

TEST_CASE("Simplify all-zero constant in bitand with bv_typet", "[core][util]")
{
  const bv_typet bv8{8};
  const symbol_exprt x{"x", bv8};
  const auto zero = bv8.all_zeros_expr();
  const bitand_exprt band{x, zero};
  REQUIRE(simplify_expr(band, empty_namespace) == zero);
}

TEST_CASE("Simplify all-ones constant in bitor with bv_typet", "[core][util]")
{
  const bv_typet bv8{8};
  const symbol_exprt x{"x", bv8};
  const auto ones = bv8.all_ones_expr();
  const bitor_exprt bor{x, ones};
  REQUIRE(simplify_expr(bor, empty_namespace) == ones);
}

TEST_CASE("Simplify flatten nested OR", "[core][util]")
{
  const symbol_exprt a{"a", bool_typet{}};
  const symbol_exprt b{"b", bool_typet{}};
  const symbol_exprt c{"c", bool_typet{}};

  // (a || (b || c)) should flatten to (a || b || c)
  const or_exprt inner{b, c};
  const or_exprt nested{a, inner};
  REQUIRE(simplify_expr(nested, empty_namespace) == or_exprt{a, b, c});
}

TEST_CASE("Simplify flatten nested AND", "[core][util]")
{
  const symbol_exprt a{"a", bool_typet{}};
  const symbol_exprt b{"b", bool_typet{}};
  const symbol_exprt c{"c", bool_typet{}};

  // (a && (b && c)) should flatten to (a && b && c)
  const and_exprt inner{b, c};
  const and_exprt nested{a, inner};
  REQUIRE(simplify_expr(nested, empty_namespace) == and_exprt{a, b, c});
}

TEST_CASE("Simplify complementary pair in OR", "[core][util]")
{
  const symbol_exprt a{"a", bool_typet{}};

  // (a || !a) should simplify to true
  const or_exprt expr{a, not_exprt{a}};
  REQUIRE(simplify_expr(expr, empty_namespace) == true_exprt{});
}

TEST_CASE("Simplify complementary pair in AND", "[core][util]")
{
  const symbol_exprt a{"a", bool_typet{}};

  // (a && !a) should simplify to false
  const and_exprt expr{a, not_exprt{a}};
  REQUIRE(simplify_expr(expr, empty_namespace) == false_exprt{});
}

TEST_CASE("Simplify complementary pair in nested OR", "[core][util]")
{
  const symbol_exprt a{"a", bool_typet{}};
  const symbol_exprt b{"b", bool_typet{}};

  // (a || (b || !a)) should simplify to true (after flattening)
  const or_exprt inner{b, not_exprt{a}};
  const or_exprt expr{a, inner};
  REQUIRE(simplify_expr(expr, empty_namespace) == true_exprt{});
}

TEST_CASE(
  "Simplify string built-ins over non-refined-string operands",
  "[core][util]")
{
  const auto application = [](
                             const irep_idt &function,
                             exprt::operandst arguments,
                             const typet &codomain)
  {
    mathematical_function_typet::domaint domain;
    for(const auto &argument : arguments)
      domain.push_back(argument.type());
    return function_application_exprt{
      symbol_exprt{function, mathematical_function_typet{domain, codomain}},
      std::move(arguments)};
  };

  SECTION("SMT-LIB-native string operands are left unchanged")
  {
    const typet string_type{ID_string};
    const typet int_type{ID_integer};
    const symbol_exprt s1{"s1", string_type};
    const symbol_exprt s2{"s2", string_type};

    const std::vector<function_application_exprt> applications = {
      application(ID_cprover_string_startswith_func, {s1, s2}, bool_typet{}),
      application(ID_cprover_string_endswith_func, {s1, s2}, bool_typet{}),
      application(ID_cprover_string_contains_func, {s1, s2}, bool_typet{}),
      application(
        ID_cprover_string_equals_ignore_case_func, {s1, s2}, bool_typet{}),
      application(ID_cprover_string_is_empty_func, {s1}, bool_typet{}),
      application(ID_cprover_string_compare_to_func, {s1, s2}, int_type),
      application(ID_cprover_string_index_of_func, {s1, s2}, int_type),
      application(ID_cprover_string_last_index_of_func, {s1, s2}, int_type),
      application(
        ID_cprover_string_char_at_func,
        {s1, from_integer(0, int_type)},
        string_type)};

    for(const auto &a : applications)
      REQUIRE(simplify_expr(a, empty_namespace) == a);
  }

  SECTION("index_of with a single (constant) string argument is unchanged")
  {
    const signedbv_typet char_type{8};
    const signedbv_typet index_type{32};
    const array_typet array_type{char_type, from_integer(2, index_type)};
    symbolt string_symbol{"str", array_type, ID_C};
    string_symbol.value = array_exprt{
      {from_integer('a', char_type), from_integer('b', char_type)}, array_type};
    symbol_tablet symbol_table;
    symbol_table.insert(string_symbol);
    const namespacet ns{symbol_table};

    const refined_string_exprt s{
      from_integer(2, index_type),
      address_of_exprt{
        index_exprt{string_symbol.symbol_expr(), from_integer(0, index_type)}}};
    const auto index_of =
      application(ID_cprover_string_index_of_func, {s}, index_type);
    REQUIRE(simplify_expr(index_of, ns) == index_of);
  }
}

TEST_CASE("Simplify sign", "[core][util]")
{
  // sign_exprt is true for a negative operand, as the solvers encode it
  const signedbv_typet int_type{32};
  REQUIRE(
    simplify_expr(sign_exprt{from_integer(-3, int_type)}, empty_namespace) ==
    true_exprt{});
  REQUIRE(
    simplify_expr(sign_exprt{from_integer(0, int_type)}, empty_namespace) ==
    false_exprt{});
  REQUIRE(
    simplify_expr(sign_exprt{from_integer(5, int_type)}, empty_namespace) ==
    false_exprt{});
  REQUIRE(
    simplify_expr(
      sign_exprt{from_integer(7, unsignedbv_typet{32})}, empty_namespace) ==
    false_exprt{});

  // the sign bit of a floating-point number, also of a zero
  const floatbv_typet float_type =
    ieee_float_spect::single_precision().to_type();
  ieee_float_valuet minus_zero = ieee_float_valuet::zero(float_type);
  minus_zero.negate();
  REQUIRE(
    simplify_expr(sign_exprt{minus_zero.to_expr()}, empty_namespace) ==
    true_exprt{});
  REQUIRE(
    simplify_expr(
      sign_exprt{ieee_float_valuet::zero(float_type).to_expr()},
      empty_namespace) == false_exprt{});
}

TEST_CASE(
  "Simplify complex arithmetic by the type of the components",
  "[core][util]")
{
  // (a + b) + c == a + (b + c) and (a * b) * c == a * (b * c)
  const auto plus_associativity = [](const typet &type)
  {
    const symbol_exprt a{"a", type};
    const symbol_exprt b{"b", type};
    const symbol_exprt c{"c", type};
    return simplify_expr(
      equal_exprt{
        plus_exprt{plus_exprt{a, b}, c}, plus_exprt{a, plus_exprt{b, c}}},
      empty_namespace);
  };
  const auto mult_associativity = [](const typet &type)
  {
    const symbol_exprt a{"a", type};
    const symbol_exprt b{"b", type};
    const symbol_exprt c{"c", type};
    return simplify_expr(
      equal_exprt{
        mult_exprt{mult_exprt{a, b}, c}, mult_exprt{a, mult_exprt{b, c}}},
      empty_namespace);
  };

  // Integer components form a ring, so addition and multiplication are
  // associative.
  const complex_typet complex_int{signedbv_typet{32}};
  REQUIRE(plus_associativity(complex_int) == true_exprt{});
  REQUIRE(mult_associativity(complex_int) == true_exprt{});

  // Fixed-point addition is associative, multiplication is not.
  fixedbv_typet fixed;
  fixed.set_width(8);
  fixed.set_integer_bits(4);
  const complex_typet complex_fixed{fixed};
  REQUIRE(plus_associativity(complex_fixed) == true_exprt{});
  REQUIRE(mult_associativity(complex_fixed).id() == ID_equal);

  // Floating-point addition and multiplication are not associative.
  const complex_typet complex_float{
    ieee_float_spect::single_precision().to_type()};
  REQUIRE(plus_associativity(complex_float).id() == ID_equal);
  REQUIRE(mult_associativity(complex_float).id() == ID_equal);
}

TEST_CASE("Simplify the difference of a pointer and itself", "[core][util]")
{
  // this test requires a proper architecture to be set up so that pointers have
  // a width
  const cmdlinet cmdline;
  config.set(cmdline);

  const pointer_typet int_pointer = pointer_type(signed_int_type());
  const symbol_exprt p{"p", int_pointer};
  const symbol_exprt q{"q", int_pointer};
  const null_pointer_exprt null{int_pointer};
  const auto difference = [](const exprt &lhs, const exprt &rhs)
  {
    minus_exprt result{lhs, rhs};
    result.type() = pointer_diff_type();
    return result;
  };

  // p - p and NULL - NULL are 0, whatever p points to
  REQUIRE(
    simplify_expr(difference(p, p), empty_namespace) ==
    from_integer(0, pointer_diff_type()));
  REQUIRE(
    simplify_expr(difference(null, null), empty_namespace) ==
    from_integer(0, pointer_diff_type()));

  // the operands need not be symbols or constants, only identical
  const symbol_exprt i{"i", signed_int_type()};
  const plus_exprt p_plus_i{p, i};
  REQUIRE(
    simplify_expr(difference(p_plus_i, p_plus_i), empty_namespace) ==
    from_integer(0, pointer_diff_type()));
  const typecast_exprt i_as_pointer{i, int_pointer};
  REQUIRE(
    simplify_expr(difference(i_as_pointer, i_as_pointer), empty_namespace) ==
    from_integer(0, pointer_diff_type()));

  // distinct operands: unchanged
  const minus_exprt p_minus_q = difference(p, q);
  REQUIRE(simplify_expr(p_minus_q, empty_namespace) == p_minus_q);
}

TEST_CASE("Simplify equalities by algebraic laws", "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  // lhs == rhs simplifies to true, and lhs != rhs to false
  const auto is_true = [&ns](const exprt &lhs, const exprt &rhs)
  {
    return simplify_expr(equal_exprt{lhs, rhs}, ns) == true_exprt{} &&
           simplify_expr(notequal_exprt{lhs, rhs}, ns) == false_exprt{};
  };
  // neither lhs == rhs nor lhs != rhs simplifies to a constant
  const auto is_undecided = [&ns](const exprt &lhs, const exprt &rhs)
  {
    return !simplify_expr(equal_exprt{lhs, rhs}, ns).is_constant() &&
           !simplify_expr(notequal_exprt{lhs, rhs}, ns).is_constant();
  };

  // Multiplication is associative and commutative, and distributes over
  // addition, for these types, modulo 2^n for the bit-vector types. The
  // simplifier already decides equalities of sums whose operands are
  // reordered, by cancelling common terms. The cases here are not decided
  // without equal_by_algebraic_laws.
  for(const typet &type :
      {typet{unsignedbv_typet{32}},
       typet{signedbv_typet{8}},
       typet{integer_typet{}},
       typet{natural_typet{}},
       typet{rational_typet{}}})
  {
    const symbol_exprt a{"a", type};
    const symbol_exprt b{"b", type};
    const symbol_exprt c{"c", type};
    const symbol_exprt d{"d", type};

    SECTION("commutativity of * for " + type.id_string())
    {
      REQUIRE(is_true(mult_exprt{a, b}, mult_exprt{b, a}));
      REQUIRE(is_true(
        mult_exprt{mult_exprt{a, b}, c}, mult_exprt{c, mult_exprt{b, a}}));
      REQUIRE(is_true(
        plus_exprt{mult_exprt{a, b}, c}, plus_exprt{c, mult_exprt{b, a}}));
    }

    SECTION("associativity of * for " + type.id_string())
    {
      REQUIRE(is_true(
        mult_exprt{mult_exprt{a, b}, c}, mult_exprt{mult_exprt{a, c}, b}));
    }

    SECTION("distributivity for " + type.id_string())
    {
      const mult_exprt product{a, plus_exprt{b, c}};
      REQUIRE(is_true(product, plus_exprt{mult_exprt{a, b}, mult_exprt{a, c}}));
      REQUIRE(is_true(product, plus_exprt{mult_exprt{c, a}, mult_exprt{b, a}}));
      REQUIRE(is_true(plus_exprt{mult_exprt{a, b}, mult_exprt{a, c}}, product));
    }

    SECTION(
      "distributivity of a product of three factors for " + type.id_string())
    {
      const multi_ary_exprt product{ID_mult, {a, b, plus_exprt{c, d}}, type};
      const multi_ary_exprt abc{ID_mult, {a, b, c}, type};
      const multi_ary_exprt dba{ID_mult, {d, b, a}, type};
      REQUIRE(is_true(product, plus_exprt{dba, abc}));
    }

    SECTION("different expressions stay undecided for " + type.id_string())
    {
      REQUIRE(is_undecided(mult_exprt{a, b}, mult_exprt{a, c}));
      REQUIRE(is_undecided(
        mult_exprt{a, plus_exprt{b, c}},
        plus_exprt{mult_exprt{a, b}, mult_exprt{b, c}}));
    }
  }

  SECTION("bit-wise operators")
  {
    const unsignedbv_typet u8{8};
    const symbol_exprt a{"a", u8};
    const symbol_exprt b{"b", u8};
    const symbol_exprt c{"c", u8};
    REQUIRE(is_true(
      bitand_exprt{bitand_exprt{a, b}, c},
      bitand_exprt{c, bitand_exprt{b, a}}));
    REQUIRE(is_true(
      bitor_exprt{bitor_exprt{a, b}, c}, bitor_exprt{c, bitor_exprt{b, a}}));
    REQUIRE(is_true(
      bitxor_exprt{bitxor_exprt{a, b}, c},
      bitxor_exprt{c, bitxor_exprt{b, a}}));
    REQUIRE(is_undecided(
      bitand_exprt{bitand_exprt{a, b}, c}, bitand_exprt{c, bitor_exprt{b, a}}));
  }

  SECTION("fixed-point multiplication is commutative only")
  {
    fixedbv_typet fixed;
    fixed.set_width(8);
    fixed.set_integer_bits(4);
    const symbol_exprt a{"a", fixed};
    const symbol_exprt b{"b", fixed};
    const symbol_exprt c{"c", fixed};
    REQUIRE(is_true(mult_exprt{a, b}, mult_exprt{b, a}));
    REQUIRE(is_true(
      mult_exprt{mult_exprt{a, b}, c}, mult_exprt{c, mult_exprt{b, a}}));
    REQUIRE(is_true(
      plus_exprt{mult_exprt{a, b}, c}, plus_exprt{c, mult_exprt{b, a}}));
    REQUIRE(is_undecided(
      mult_exprt{mult_exprt{a, b}, c}, mult_exprt{a, mult_exprt{b, c}}));
    REQUIRE(is_undecided(
      mult_exprt{mult_exprt{a, b}, c}, mult_exprt{mult_exprt{a, c}, b}));
    REQUIRE(is_undecided(
      mult_exprt{a, plus_exprt{b, c}},
      plus_exprt{mult_exprt{a, b}, mult_exprt{a, c}}));
  }

  SECTION("floating-point + and * are commutative only")
  {
    const floatbv_typet float_type =
      ieee_float_spect::single_precision().to_type();
    const symbol_exprt a{"a", float_type};
    const symbol_exprt b{"b", float_type};
    const symbol_exprt c{"c", float_type};
    REQUIRE(is_true(plus_exprt{a, b}, plus_exprt{b, a}));
    REQUIRE(is_true(mult_exprt{a, b}, mult_exprt{b, a}));
    REQUIRE(is_true(
      plus_exprt{plus_exprt{a, b}, c}, plus_exprt{c, plus_exprt{b, a}}));
    REQUIRE(is_undecided(
      plus_exprt{plus_exprt{a, b}, c}, plus_exprt{a, plus_exprt{b, c}}));
    REQUIRE(is_undecided(
      plus_exprt{plus_exprt{a, b}, c}, plus_exprt{plus_exprt{a, c}, b}));
    REQUIRE(is_undecided(
      mult_exprt{mult_exprt{a, b}, c}, mult_exprt{a, mult_exprt{b, c}}));
    REQUIRE(is_undecided(
      mult_exprt{a, plus_exprt{b, c}},
      plus_exprt{mult_exprt{a, b}, mult_exprt{a, c}}));
  }

  SECTION("vectors of floating-point numbers")
  {
    const vector_typet vector_type{
      unsignedbv_typet{32},
      ieee_float_spect::single_precision().to_type(),
      from_integer(4, unsignedbv_typet{32})};
    const symbol_exprt a{"a", vector_type};
    const symbol_exprt b{"b", vector_type};
    const symbol_exprt c{"c", vector_type};
    REQUIRE(is_undecided(
      mult_exprt{mult_exprt{a, b}, c}, mult_exprt{a, mult_exprt{b, c}}));
    REQUIRE(is_undecided(
      mult_exprt{a, plus_exprt{b, c}},
      plus_exprt{mult_exprt{a, b}, mult_exprt{a, c}}));
    // These have common addends, which made eliminate_common_addends abort.
    REQUIRE(is_undecided(
      plus_exprt{plus_exprt{a, b}, c}, plus_exprt{a, plus_exprt{b, c}}));
    // Floating-point addition rounds, so b + a == c + a does not imply
    // b == c.
    const equal_exprt common_addend{plus_exprt{b, a}, plus_exprt{c, a}};
    REQUIRE(simplify_expr(common_addend, ns) == common_addend);
  }

  SECTION("vectors of integers")
  {
    const vector_typet vector_type{
      unsignedbv_typet{32},
      unsignedbv_typet{32},
      from_integer(4, unsignedbv_typet{32})};
    const symbol_exprt a{"a", vector_type};
    const symbol_exprt b{"b", vector_type};
    const symbol_exprt c{"c", vector_type};
    // Both equalities hold element-wise, modulo 2^32, but the simplifier
    // applies neither commutativity nor cancellation to vectors. It used to
    // abort in eliminate_common_addends, as from_integer cannot build a zero
    // vector.
    const equal_exprt commuted{plus_exprt{a, b}, plus_exprt{b, a}};
    const exprt commuted_result = simplify_expr(commuted, ns);
    REQUIRE((commuted_result == commuted || commuted_result == true_exprt{}));
    const equal_exprt common_addend{plus_exprt{b, a}, plus_exprt{c, a}};
    const exprt common_addend_result = simplify_expr(common_addend, ns);
    REQUIRE(
      (common_addend_result == common_addend ||
       common_addend_result == equal_exprt{b, c}));
  }
}

TEST_CASE("Simplify equalities with common addends", "[core][util]")
{
  // pointer types need a width
  const cmdlinet cmdline;
  config.set(cmdline);

  symbol_tablet symbol_table;
  const c_enum_typet enum_type{signedbv_typet{32}};
  symbol_table.add(type_symbolt{"tag-E", enum_type, ID_C});
  const namespacet ns{symbol_table};

  // Adding a is injective for these types, modulo 2^n for the bit-vector and
  // fixed-point types, so x + a == y + a is x == y.
  fixedbv_typet fixed;
  fixed.set_width(8);
  fixed.set_integer_bits(4);
  for(const typet &type :
      {typet{unsignedbv_typet{32}},
       typet{signedbv_typet{8}},
       typet{fixed},
       typet{integer_typet{}},
       typet{natural_typet{}},
       typet{rational_typet{}},
       typet{real_typet{}}})
  {
    SECTION("common addends cancel for " + type.id_string())
    {
      const symbol_exprt a{"a", type};
      const symbol_exprt x{"x", type};
      const symbol_exprt y{"y", type};
      REQUIRE(
        simplify_expr(equal_exprt{plus_exprt{x, a}, plus_exprt{y, a}}, ns) ==
        equal_exprt{x, y});
      REQUIRE(
        simplify_expr(equal_exprt{plus_exprt{x, a}, a}, ns) ==
        equal_exprt{x, from_integer(0, type)});
    }
  }

  SECTION("common offsets of pointers cancel")
  {
    const pointer_typet int_pointer = pointer_type(signed_int_type());
    const symbol_exprt p{"p", int_pointer};
    const symbol_exprt q{"q", int_pointer};
    const symbol_exprt i{"i", c_index_type()};
    REQUIRE(
      simplify_expr(equal_exprt{plus_exprt{p, i}, plus_exprt{q, i}}, ns) ==
      equal_exprt{p, q});
  }

  // The simplifier does not recognise or remove the zeros of these types, or
  // from_integer cannot build them, so eliminate_common_addends must not
  // replace common addends with zeros. It used to, and simplify_expr then
  // recursed until the stack overflowed or aborted in from_integer.
  struct named_typet
  {
    std::string name;
    typet type;
  };
  for(const named_typet &named_type :
      {named_typet{"bv", bv_typet{8}},
       named_typet{"c_bool", c_bool_typet{8}},
       named_typet{"c_bit_field", c_bit_field_typet{signedbv_typet{32}, 4}},
       named_typet{"c_enum", enum_type},
       named_typet{"c_enum_tag", c_enum_tag_typet{"tag-E"}},
       named_typet{"range [1, 10]", integer_range_typet{1, 10}},
       named_typet{"range [-5, 5]", integer_range_typet{-5, 5}}})
  {
    SECTION("common addends stay for " + named_type.name)
    {
      const symbol_exprt a{"a", named_type.type};
      const symbol_exprt x{"x", named_type.type};
      const symbol_exprt y{"y", named_type.type};
      // CHECK rather than REQUIRE, to run each of them without the fix
      const equal_exprt common_addend{plus_exprt{x, a}, plus_exprt{y, a}};
      const exprt common_addend_result = simplify_expr(common_addend, ns);
      CHECK(
        (common_addend_result == common_addend ||
         common_addend_result == equal_exprt{x, y}));
      const equal_exprt commuted{plus_exprt{a, x}, plus_exprt{x, a}};
      const exprt commuted_result = simplify_expr(commuted, ns);
      CHECK((commuted_result == commuted || commuted_result == true_exprt{}));
      const equal_exprt only_addend{plus_exprt{x, a}, a};
      CHECK(simplify_expr(only_addend, ns) == only_addend);
    }
  }
}

TEST_CASE("Simplify relations of sums with constants", "[core][util]")
{
  symbol_tablet symbol_table;
  const c_enum_typet enum_type{signedbv_typet{32}};
  symbol_table.add(type_symbolt{"tag-E", enum_type, ID_C});
  const namespacet ns{symbol_table};

  // simplify_inequality_rhs_is_constant moves the constants in a sum to the
  // right-hand side of == and !=. For bit-vectors, it subtracts modulo 2^n.
  for(const typet &type :
      {typet{unsignedbv_typet{32}},
       typet{signedbv_typet{8}},
       typet{integer_typet{}},
       typet{natural_typet{}}})
  {
    SECTION("constants move for " + type.id_string())
    {
      const symbol_exprt x{"x", type};
      const exprt one = from_integer(1, type);
      const exprt two = from_integer(2, type);
      REQUIRE(
        simplify_expr(equal_exprt{plus_exprt{x, one}, two}, ns) ==
        equal_exprt{x, one});
      // the simplifier turns != over bit-vectors into a negated ==
      const exprt x_notequal_one = can_cast_type<integer_bitvector_typet>(type)
                                     ? exprt{not_exprt{equal_exprt{x, one}}}
                                     : exprt{notequal_exprt{x, one}};
      REQUIRE(
        simplify_expr(notequal_exprt{plus_exprt{x, one}, two}, ns) ==
        x_notequal_one);
      REQUIRE(
        simplify_expr(equal_exprt{two, plus_exprt{one, x}}, ns) ==
        equal_exprt{x, one});
      if(type.id() != ID_natural)
      {
        REQUIRE(
          simplify_expr(
            equal_exprt{plus_exprt{x, from_integer(3, type)}, two}, ns) ==
          equal_exprt{x, from_integer(-1, type)});
      }
    }
  }

  SECTION("constants stay for natural if the difference is negative")
  {
    // x + 3 == 2 has no solution in the naturals, and from_integer cannot
    // build -1 for them. It used to abort.
    const natural_typet type;
    const symbol_exprt x{"x", type};
    const plus_exprt x_plus_three{x, from_integer(3, type)};
    SECTION("=")
    {
      const equal_exprt equal{x_plus_three, from_integer(2, type)};
      const exprt equal_result = simplify_expr(equal, ns);
      CHECK((equal_result == equal || equal_result == false_exprt{}));
    }
    SECTION("notequal")
    {
      const notequal_exprt notequal{x_plus_three, from_integer(2, type)};
      const exprt notequal_result = simplify_expr(notequal, ns);
      CHECK((notequal_result == notequal || notequal_result == true_exprt{}));
    }
  }

  // simplify_plus does not remove the zeros of these types from sums, or
  // from_integer cannot build them, so simplify_inequality_rhs_is_constant
  // must not move constants. For c_bool, c_bit_field, c_enum and the ranges,
  // it used to, and simplify_expr then recursed until the stack overflowed or
  // aborted in from_integer. It never moved the constants of bv and
  // c_enum_tag, as to_integer cannot read them.
  struct named_typet
  {
    std::string name;
    typet type;
  };
  // from_integer has no case for c_enum_tag
  const auto constant = [&enum_type](int value, const typet &type)
  {
    if(type.id() == ID_c_enum_tag)
      return constant_exprt{from_integer(value, enum_type).get_value(), type};
    return from_integer(value, type);
  };
  for(const named_typet &named_type :
      {named_typet{"bv", bv_typet{8}},
       named_typet{"c_bool", c_bool_typet{8}},
       named_typet{"c_bit_field", c_bit_field_typet{signedbv_typet{32}, 4}},
       named_typet{"c_enum", enum_type},
       named_typet{"c_enum_tag", c_enum_tag_typet{"tag-E"}},
       named_typet{"range [1, 10]", integer_range_typet{1, 10}},
       named_typet{"range [-5, 5]", integer_range_typet{-5, 5}}})
  {
    SECTION("constants stay for " + named_type.name)
    {
      const typet &type = named_type.type;
      const symbol_exprt x{"x", type};
      const constant_exprt one = constant(1, type);
      const plus_exprt x_plus_one{x, one};
      for(const irep_idt &relation :
          {ID_equal, ID_notequal, ID_lt, ID_le, ID_gt, ID_ge})
      {
        SECTION(id2string(relation))
        {
          const binary_relation_exprt x_plus_one_rel_one{
            x_plus_one, relation, one};
          CHECK(simplify_expr(x_plus_one_rel_one, ns) == x_plus_one_rel_one);
        }
      }
      SECTION("swapped")
      {
        CHECK(
          simplify_expr(equal_exprt{one, x_plus_one}, ns) ==
          equal_exprt{x_plus_one, one});
      }
      if(
        type.id() != ID_range || (to_integer_range_type(type).from() <= 0 &&
                                  to_integer_range_type(type).to() >= 0))
      {
        SECTION("zero")
        {
          const constant_exprt zero = constant(0, type);
          const equal_exprt x_plus_zero_equal_zero{plus_exprt{x, zero}, zero};
          CHECK(
            simplify_expr(x_plus_zero_equal_zero, ns) ==
            x_plus_zero_equal_zero);
        }
      }
    }
  }
}
