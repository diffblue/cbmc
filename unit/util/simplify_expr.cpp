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

TEST_CASE("Simplify nested if-then-else with same condition", "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  const symbol_exprt c{"c", bool_typet{}};
  const symbol_exprt a{"a", signedbv_typet{32}};
  const symbol_exprt b{"b", signedbv_typet{32}};

  // (c ? a : (c ? a : b)) should simplify to (c ? a : b)
  // because in the false branch, c is false, so inner (c ? a : b) -> b
  const if_exprt inner{c, a, b};
  const if_exprt nested{c, a, inner};
  const exprt result = simplify_expr(nested, ns);
  REQUIRE(result == if_exprt{c, a, b});
}

TEST_CASE(
  "Simplify nested if: AND condition substitutes conjuncts in true branch",
  "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  const symbol_exprt a{"a", bool_typet{}};
  const symbol_exprt b{"b", bool_typet{}};
  const symbol_exprt y{"y", signedbv_typet{32}};
  const symbol_exprt z{"z", signedbv_typet{32}};
  const symbol_exprt w{"w", signedbv_typet{32}};

  // if(a && b, if(a, y, z), w): in the true branch a is known true, so the
  // inner if(a, y, z) collapses to y.
  const if_exprt inner{a, y, z};
  const if_exprt nested{and_exprt{a, b}, inner, w};
  REQUIRE(simplify_expr(nested, ns) == if_exprt{and_exprt{a, b}, y, w});

  // The whole condition a && b is true in the true branch, too: its operands
  // become true, and then true && true becomes true.
  const if_exprt nested_same{
    and_exprt{a, b}, if_exprt{and_exprt{a, b}, y, z}, w};
  REQUIRE(simplify_expr(nested_same, ns) == if_exprt{and_exprt{a, b}, y, w});
}

TEST_CASE(
  "Simplify nested if: OR condition substitutes disjuncts in false branch",
  "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  const symbol_exprt a{"a", bool_typet{}};
  const symbol_exprt b{"b", bool_typet{}};
  const symbol_exprt x{"x", signedbv_typet{32}};
  const symbol_exprt y{"y", signedbv_typet{32}};
  const symbol_exprt z{"z", signedbv_typet{32}};

  // if(a || b, x, if(a, y, z)): in the false branch a is known false, so the
  // inner if(a, y, z) collapses to z.
  const if_exprt inner{a, y, z};
  const if_exprt nested{or_exprt{a, b}, x, inner};
  REQUIRE(simplify_expr(nested, ns) == if_exprt{or_exprt{a, b}, x, z});
}

TEST_CASE(
  "Simplify nested if: negated conjunct flips polarity in true branch",
  "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  const symbol_exprt a{"a", bool_typet{}};
  const symbol_exprt b{"b", bool_typet{}};
  const symbol_exprt y{"y", signedbv_typet{32}};
  const symbol_exprt z{"z", signedbv_typet{32}};
  const symbol_exprt w{"w", signedbv_typet{32}};

  // if(a && !b, if(b, y, z), w): in the true branch a is true and b is false,
  // so the inner if(b, y, z) collapses to z.
  const if_exprt inner{b, y, z};
  const if_exprt nested{and_exprt{a, not_exprt{b}}, inner, w};
  REQUIRE(
    simplify_expr(nested, ns) == if_exprt{and_exprt{a, not_exprt{b}}, z, w});
}

TEST_CASE(
  "Simplify nested if: the condition is not substituted for an lvalue",
  "[core][util]")
{
  const symbol_exprt c{"c", bool_typet{}};
  const pointer_typet pointer_type{bool_typet{}, 64};

  // In if(c, &c, NULL) the operand of & denotes the object c, not its value,
  // so it must not be replaced by true.
  const if_exprt e{
    c, address_of_exprt{c, pointer_type}, null_pointer_exprt{pointer_type}};
  REQUIRE(simplify_expr(e, empty_namespace) == e);
}

TEST_CASE(
  "Simplify nested if: negated outer condition (swap branches)",
  "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  const symbol_exprt c{"c", bool_typet{}};
  const symbol_exprt y{"y", signedbv_typet{32}};
  const symbol_exprt z{"z", signedbv_typet{32}};
  const symbol_exprt w{"w", signedbv_typet{32}};

  // if(!c, if(c, y, z), w) == if(c, w, if(c, y, z)); in the (swapped) false
  // branch c is known false, so the inner if(c, y, z) collapses to z.
  const if_exprt inner{c, y, z};
  const if_exprt nested{not_exprt{c}, inner, w};
  REQUIRE(simplify_expr(nested, ns) == if_exprt{c, w, z});
}

TEST_CASE(
  "Simplify nested if: conditions are split only where that is sound",
  "[core][util]")
{
  const namespacet &ns = empty_namespace;

  const symbol_exprt a{"a", bool_typet{}};
  const symbol_exprt b{"b", bool_typet{}};
  const symbol_exprt x{"x", signedbv_typet{32}};
  const symbol_exprt y{"y", signedbv_typet{32}};
  const symbol_exprt z{"z", signedbv_typet{32}};
  const symbol_exprt w{"w", signedbv_typet{32}};

  SECTION("an AND condition is not split in the false branch")
  {
    // a && b being false says nothing about a alone.
    const if_exprt nested{and_exprt{a, b}, y, if_exprt{a, z, w}};
    REQUIRE(simplify_expr(nested, ns) == nested);
  }

  SECTION("an OR condition is not split in the true branch")
  {
    // a || b being true says nothing about a alone.
    const if_exprt nested{or_exprt{a, b}, if_exprt{a, z, w}, y};
    REQUIRE(simplify_expr(nested, ns) == nested);
  }

  SECTION("a negated disjunct is true in the false branch")
  {
    // In the false branch of if(a || !b, ...), !b is false, i.e., b is true.
    const or_exprt cond{a, not_exprt{b}};
    const if_exprt nested{cond, y, if_exprt{b, z, w}};
    REQUIRE(simplify_expr(nested, ns) == if_exprt{cond, y, z});
  }

  SECTION("facts of an enclosing if survive a nested if")
  {
    // a is false in the false branch of the outer if, including below the
    // if on b.
    const if_exprt nested{a, x, if_exprt{b, y, if_exprt{a, z, w}}};
    REQUIRE(simplify_expr(nested, ns) == if_exprt{a, x, if_exprt{b, y, w}});
  }
}

TEST_CASE(
  "Simplify nested if: conditions are not substituted for bound variables",
  "[core][util]")
{
  const namespacet &ns = empty_namespace;

  const symbol_exprt y{"y", bool_typet{}};

  SECTION("a quantifier binding the condition symbol")
  {
    // In if(x, forall x. x, y) the bound x is a different variable than the
    // condition x.
    const symbol_exprt x{"x", bool_typet{}};
    const if_exprt e{x, forall_exprt{x, x}, y};
    REQUIRE(simplify_expr(e, ns) == e);
  }

  // In if(i > 0, B, ...), where the binder B binds i, the condition i > 0 is
  // about the free i and must not be substituted for i > 0 within B.
  const symbol_exprt i{"i", integer_typet{}};
  const binary_relation_exprt i_gt_0{
    i, ID_gt, from_integer(0, integer_typet{})};
  // Require that B is simplified within the true branch of if(i > 0, B, F)
  // exactly as it is on its own.
  const auto require_unaffected =
    [&i_gt_0, &ns](const exprt &binder, const exprt &false_case)
  {
    const exprt result =
      simplify_expr(if_exprt{i_gt_0, binder, false_case}, ns);
    REQUIRE(result.id() == ID_if);
    REQUIRE(to_if_expr(result).cond() == i_gt_0);
    REQUIRE(to_if_expr(result).true_case() == simplify_expr(binder, ns));
  };

  SECTION("forall over a term that mentions the bound variable")
  {
    // forall i. i > 0 is false, whatever the value of the free i.
    require_unaffected(forall_exprt{i, i_gt_0}, y);
  }

  SECTION("exists over a term that mentions the bound variable")
  {
    // exists i. !(i > 0) is true, whatever the value of the free i.
    require_unaffected(exists_exprt{i, not_exprt{i_gt_0}}, y);
  }

  SECTION("lambda over a term that mentions the bound variable")
  {
    // lambda i. i > 0 is not the constant function true.
    const lambda_exprt lambda{{i}, i_gt_0};
    require_unaffected(lambda, symbol_exprt{"f", lambda.type()});
  }

  SECTION("array comprehension over a term that mentions the bound variable")
  {
    // The element at index 0 of array_comprehension i. i > 0 is false.
    const array_typet array_type{
      bool_typet{}, from_integer(2, integer_typet{})};
    const array_comprehension_exprt comprehension{i, i_gt_0, array_type};
    require_unaffected(comprehension, symbol_exprt{"a", array_type});
  }

  SECTION("let over a term that mentions the bound variable")
  {
    // let i = 0 in i > 0 is false, whatever the value of the free i.
    require_unaffected(
      let_exprt{i, from_integer(0, integer_typet{}), i_gt_0}, y);
  }

  SECTION("a let binding the condition symbol")
  {
    // In if(x, let x = y in x, y) the let-bound x is y, not true.
    const symbol_exprt x{"x", bool_typet{}};
    const if_exprt e{x, let_exprt{x, y, x}, y};
    REQUIRE(simplify_expr(e, ns) == e);
  }

  SECTION("the value of a let is outside its scope")
  {
    // In if(x, let z = x in z, y) the value x is the condition x, which is
    // true in the true branch.
    const symbol_exprt x{"x", bool_typet{}};
    const symbol_exprt z{"z", bool_typet{}};
    const if_exprt e{x, let_exprt{z, x, z}, y};
    REQUIRE(
      simplify_expr(e, ns) == if_exprt{x, let_exprt{z, true_exprt{}, z}, y});
  }
}
