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
#include <util/fixedbv.h>
#include <util/ieee_float.h>
#include <util/mathematical_expr.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/pointer_predicates.h>
#include <util/replace_symbol.h>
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

TEST_CASE("Simplify extractbits over concatenation", "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  // extractbits(concat(a, b), 0, u8) where a,b are 8-bit -> b
  const unsignedbv_typet u8{8};
  const unsignedbv_typet u16{16};
  const symbol_exprt a{"a", u8};
  const symbol_exprt b{"b", u8};
  const concatenation_exprt cat{{a, b}, u16};
  const extractbits_exprt extract{cat, from_integer(0, u16), u8};
  const auto result = simplify_expr(extract, ns);
  REQUIRE(result == b);
}

TEST_CASE("Simplify extractbits dropping trailing operand", "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  // extractbits(concat(a, b, c), start=23, end=8) where a,b,c are 8-bit
  // should drop c and simplify to concat(a, b) or equivalent
  const unsignedbv_typet u8{8};
  const unsignedbv_typet u16{16};
  const unsignedbv_typet u24{24};
  const symbol_exprt a{"a", u8};
  const symbol_exprt b{"b", u8};
  const symbol_exprt c{"c", u8};
  const concatenation_exprt cat{{a, b, c}, u24};
  const extractbits_exprt extract{cat, from_integer(8, u24), u16};
  const auto result = simplify_expr(extract, ns);
  // c is entirely below the extracted range and should be dropped
  const concatenation_exprt expected{{a, b}, u16};
  REQUIRE(result == expected);
}

TEST_CASE(
  "Simplify extractbits dropping leading and trailing operands",
  "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  // extractbits(concat(a, b, c), end=8, u8) where a,b,c are 8-bit -> b:
  // a is entirely above and c entirely below the extracted range, so both
  // are dropped in a single call (exercises the new_index decrement together
  // with reducing the concatenation to a single surviving operand).
  const unsignedbv_typet u8{8};
  const unsignedbv_typet u24{24};
  const symbol_exprt a{"a", u8};
  const symbol_exprt b{"b", u8};
  const symbol_exprt c{"c", u8};
  const concatenation_exprt cat{{a, b, c}, u24};
  const extractbits_exprt extract{cat, from_integer(8, u24), u8};
  REQUIRE(simplify_expr(extract, ns) == b);
}

TEST_CASE(
  "Simplify extractbits within a single operand of a concatenation",
  "[core][util]")
{
  const symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  // extractbits(concat(a, b), end=2, u4) where a,b are 8-bit: the extracted
  // range lies entirely within b, so this reduces to extractbits(b, 2, u4).
  // Guards the pre-existing single-operand simplification.
  const unsignedbv_typet u4{4};
  const unsignedbv_typet u8{8};
  const unsignedbv_typet u16{16};
  const symbol_exprt a{"a", u8};
  const symbol_exprt b{"b", u8};
  const concatenation_exprt cat{{a, b}, u16};
  const extractbits_exprt extract{cat, from_integer(2, u16), u4};
  const extractbits_exprt expected{b, from_integer(2, u16), u4};
  REQUIRE(simplify_expr(extract, ns) == expected);
}

/// Substitute \p values for the symbols in \p expr and simplify the result.
static exprt evaluate(
  exprt expr,
  const replace_symbolt &values,
  const namespacet &ns = empty_namespace)
{
  values(expr);
  return simplify_expr(std::move(expr), ns);
}

TEST_CASE(
  "Simplify extractbits keeping several operands of a concatenation",
  "[core][util]")
{
  const namespacet &ns = empty_namespace;

  // concat(a:u3, b:u5, c:u7, d:u4) is 19 bits; bits [12:5] lie in b and c.
  const unsignedbv_typet u3{3}, u4{4}, u5{5}, u7{7}, u8{8}, u12{12}, u19{19};
  const symbol_exprt a{"a", u3}, b{"b", u5}, c{"c", u7}, d{"d", u4};
  const concatenation_exprt cat{{a, b, c, d}, u19};
  const extractbits_exprt extract{cat, from_integer(5, u19), u8};
  const exprt result = simplify_expr(extract, ns);
  const extractbits_exprt expected{
    concatenation_exprt{{b, c}, u12}, from_integer(1, u19), u8};
  REQUIRE(result == expected);

  // a:b:c:d = 101:10011:1101010:1001, bits [12:5] are 11:110101
  replace_symbolt values;
  values.insert(a, from_integer(0x5, u3));
  values.insert(b, from_integer(0x13, u5));
  values.insert(c, from_integer(0x6a, u7));
  values.insert(d, from_integer(0x9, u4));
  REQUIRE(evaluate(extract, values) == from_integer(0xf5, u8));
  REQUIRE(evaluate(result, values) == from_integer(0xf5, u8));
}

TEST_CASE("Simplify extractbits over extractbits", "[core][util]")
{
  const namespacet &ns = empty_namespace;

  // A full-width extract of an extract becomes a single extract of the
  // original source, also when the integer types differ.
  const unsignedbv_typet u32{32}, u64{64};
  const signedbv_typet s32{32};
  const symbol_exprt x{"x", u64};
  const extractbits_exprt inner{x, from_integer(8, u64), u32};
  const extractbits_exprt extract{inner, from_integer(0, u32), s32};
  const extractbits_exprt expected{x, from_integer(8, u64), s32};
  REQUIRE(simplify_expr(extract, ns) == expected);
}

TEST_CASE(
  "Simplify extractbits over concatenation with non-integer types",
  "[core][util]")
{
  const namespacet &ns = empty_namespace;

  const floatbv_typet float_type =
    ieee_float_spect::single_precision().to_type();
  replace_symbolt values;

  // Where the simplified expression differs from the original one, the
  // sections below also check that both have the same value once constants
  // are substituted for the symbols.

  SECTION("floatbv result: operands are dropped, the bits are kept")
  {
    // A typecast to floatbv would convert the value, so the extract over the
    // reduced concatenation must remain an extract.
    const signedbv_typet s16{16}, s32{32}, s48{48};
    const symbol_exprt a{"a", s16}, b{"b", s16}, c{"c", s16};
    const concatenation_exprt cat{{a, b, c}, s48};
    const extractbits_exprt extract{cat, from_integer(0, s48), float_type};
    const exprt result = simplify_expr(extract, ns);
    const extractbits_exprt expected{
      concatenation_exprt{{b, c}, s32}, from_integer(0, s48), float_type};
    REQUIRE(result == expected);

    // 0x3f800000 is the encoding of 1.0f
    values.insert(a, from_integer(0, s16));
    values.insert(b, from_integer(0x3f80, s16));
    values.insert(c, from_integer(0, s16));
    const constant_exprt one = ieee_float_valuet::one(float_type).to_expr();
    REQUIRE(evaluate(extract, values) == one);
    REQUIRE(evaluate(result, values) == one);
  }

  SECTION("floatbv result covering the whole concatenation: unchanged")
  {
    const signedbv_typet s16{16}, s32{32};
    const symbol_exprt b{"b", s16}, c{"c", s16};
    const extractbits_exprt extract{
      concatenation_exprt{{b, c}, s32}, from_integer(0, s32), float_type};
    REQUIRE(simplify_expr(extract, ns) == extract);
  }

  SECTION("floatbv result over a nested extract: the extracts are merged")
  {
    const unsignedbv_typet u32{32}, u64{64};
    const symbol_exprt x{"x", u64};
    const extractbits_exprt inner{x, from_integer(8, u64), u32};
    const extractbits_exprt extract{inner, from_integer(0, u32), float_type};
    const exprt result = simplify_expr(extract, ns);
    const extractbits_exprt expected{x, from_integer(8, u64), float_type};
    REQUIRE(result == expected);

    // bits [39:8] of x are 0x80000000, the encoding of -0.0f
    values.insert(x, from_integer(0x8000000000, u64));
    const exprt original_value = evaluate(extract, values);
    REQUIRE(original_value.is_constant());
    REQUIRE(evaluate(result, values) == original_value);
  }

  SECTION("c_bool result covering the whole concatenation: unchanged")
  {
    // A typecast to c_bool would turn any non-zero value into 1.
    const unsignedbv_typet u4{4}, u8{8};
    const symbol_exprt a{"a", u4}, b{"b", u4};
    const extractbits_exprt extract{
      concatenation_exprt{{a, b}, u8}, from_integer(0, u8), c_bool_typet{8}};
    REQUIRE(simplify_expr(extract, ns) == extract);
  }

  SECTION("floatbv operand extracted as an integer: the bits are kept")
  {
    // A typecast from floatbv to an integer type would convert the value.
    const unsignedbv_typet u32{32}, u64{64};
    const symbol_exprt f{"f", float_type}, x{"x", u32};
    const extractbits_exprt extract{
      concatenation_exprt{{f, x}, u64}, from_integer(32, u64), u32};
    const exprt result = simplify_expr(extract, ns);
    const extractbits_exprt expected{f, from_integer(0, u64), u32};
    REQUIRE(result == expected);

    values.insert(f, ieee_float_valuet::one(float_type).to_expr());
    values.insert(x, from_integer(0x12345678, u32));
    REQUIRE(evaluate(extract, values) == from_integer(0x3f800000, u32));
    REQUIRE(evaluate(result, values) == from_integer(0x3f800000, u32));
  }

  SECTION("floatbv concatenation: the reduced concatenation is a bv")
  {
    // Narrowing the floatbv type would leave an exponent of width 0, and
    // simplifying the result with constant operands would not terminate.
    const unsignedbv_typet u8{8}, u16{16};
    const symbol_exprt p{"p", u8}, q{"q", u8}, r{"r", u16};
    const concatenation_exprt cat{{p, q, r}, float_type};
    const extractbits_exprt extract{cat, from_integer(8, u16), u16};
    const exprt result = simplify_expr(extract, ns);
    const extractbits_exprt expected{
      concatenation_exprt{{q, r}, bv_typet{24}}, from_integer(8, u16), u16};
    REQUIRE(result == expected);

    values.insert(p, from_integer(0x12, u8));
    values.insert(q, from_integer(0x34, u8));
    values.insert(r, from_integer(0x5678, u16));
    REQUIRE(evaluate(extract, values) == from_integer(0x3456, u16));
    REQUIRE(evaluate(result, values) == from_integer(0x3456, u16));
  }

  SECTION("operand without a width: unchanged")
  {
    const unsignedbv_typet u8{8}, u16{16};
    const symbol_exprt a{"a", u8}, b{"b", u8};
    const symbol_exprt empty{"empty", struct_typet{}};
    const extractbits_exprt extract{
      concatenation_exprt{{a, empty, b}, u16}, from_integer(0, u16), u8};
    REQUIRE(simplify_expr(extract, ns) == extract);
  }
}

TEST_CASE("Bit reinterpretations", "[core][util]")
{
  const unsignedbv_typet u8{8}, u16{16}, u32{32}, u64{64};
  const signedbv_typet s32{32};
  const bv_typet bv32{32};
  const floatbv_typet float_type =
    ieee_float_spect::single_precision().to_type();
  fixedbv_typet fixedbv_type;
  fixedbv_type.set_width(32);
  fixedbv_type.set_integer_bits(16);

  REQUIRE(is_bit_reinterpretation(u32, s32));
  REQUIRE(is_bit_reinterpretation(s32, bv32));
  REQUIRE(is_bit_reinterpretation(bv32, u32));
  REQUIRE(is_bit_reinterpretation(float_type, float_type));
  REQUIRE_FALSE(is_bit_reinterpretation(u16, u32));
  REQUIRE_FALSE(is_bit_reinterpretation(float_type, u32));
  REQUIRE_FALSE(is_bit_reinterpretation(u32, float_type));
  REQUIRE_FALSE(is_bit_reinterpretation(bv32, float_type));
  REQUIRE_FALSE(is_bit_reinterpretation(fixedbv_type, u32));
  REQUIRE_FALSE(is_bit_reinterpretation(u32, fixedbv_type));
  REQUIRE_FALSE(is_bit_reinterpretation(u8, c_bool_typet{8}));
  REQUIRE_FALSE(is_bit_reinterpretation(pointer_typet{void_type(), 64}, u64));
}

TEST_CASE("Simplify concatenation keeping the bits", "[core][util]")
{
  const cbmc_invariants_should_throwt invariants_throw;
  const namespacet &ns = empty_namespace;

  const unsignedbv_typet u8{8}, u16{16}, u32{32}, u64{64};
  const signedbv_typet s32{32};
  const floatbv_typet float_type =
    ieee_float_spect::single_precision().to_type();
  const floatbv_typet half_type = ieee_float_spect::half_precision().to_type();
  replace_symbolt values;

  // the single-precision number with the bits 0x12345678
  ieee_float_valuet float_bits{float_type};
  float_bits.unpack(0x12345678);

  SECTION("constants merged into a floatbv concatenation")
  {
    // A typecast would convert the integer 0x12345678 to floatbv.
    const concatenation_exprt cat{
      {from_integer(0x12, u8),
       from_integer(0x34, u8),
       from_integer(0x5678, u16)},
      float_type};
    REQUIRE(simplify_expr(cat, ns) == float_bits.to_expr());
  }

  SECTION("a floatbv constant merged with an integer constant")
  {
    // The merged constant of width 64 must not keep the floatbv type.
    const concatenation_exprt cat{
      {ieee_float_valuet::one(float_type).to_expr(), from_integer(0, u32)},
      u64};
    REQUIRE(
      simplify_expr(cat, ns) ==
      from_integer(mp_integer{0x3f800000} * power(2, 32), u64));
  }

  SECTION("a null pointer constant is not merged")
  {
    // The value of a null pointer constant is not a bit pattern.
    const concatenation_exprt cat{
      {null_pointer_exprt{pointer_typet{void_type(), 64}},
       from_integer(0, u64)},
      unsignedbv_typet{128}};
    REQUIRE(simplify_expr(cat, ns) == cat);
  }

  SECTION("extracts merged in a floatbv concatenation")
  {
    // A typecast of the merged extract to floatbv would convert the value.
    const symbol_exprt x{"x", u32};
    const concatenation_exprt cat{
      {extractbits_exprt{x, 16, u16}, extractbits_exprt{x, 0, u16}},
      float_type};
    const exprt result = simplify_expr(cat, ns);
    REQUIRE(
      result ==
      concatenation_exprt{{typecast_exprt{x, bv_typet{32}}}, float_type});

    values.insert(x, from_integer(0x12345678, u32));
    REQUIRE(evaluate(cat, values) == float_bits.to_expr());
    REQUIRE(evaluate(result, values) == float_bits.to_expr());
  }

  SECTION("extracts of floatbv type merged in an integer concatenation")
  {
    // The merged extract must not have a floatbv type of width 32 with the
    // fraction of a half-precision one.
    const symbol_exprt x{"x", u32};
    const concatenation_exprt cat{
      {extractbits_exprt{x, 16, half_type}, extractbits_exprt{x, 0, half_type}},
      u32};
    REQUIRE(simplify_expr(cat, ns) == x);

    values.insert(x, from_integer(0x3c004000, u32));
    REQUIRE(evaluate(cat, values) == from_integer(0x3c004000, u32));
  }

  SECTION("typecasts that convert the value are kept")
  {
    // 0x3c00 and 0x4000 are 1.0 and 2.0 in half precision
    const symbol_exprt x{"x", u32};
    const concatenation_exprt cat{
      {typecast_exprt{extractbits_exprt{x, 16, half_type}, u16},
       typecast_exprt{extractbits_exprt{x, 0, half_type}, u16}},
      u32};
    REQUIRE(simplify_expr(cat, ns) == cat);

    values.insert(x, from_integer(0x3c004000, u32));
    REQUIRE(evaluate(cat, values) == from_integer(0x00010002, u32));
  }

  SECTION("typecasts that change the width are kept")
  {
    const symbol_exprt x{"x", u32};
    const concatenation_exprt cat{
      {typecast_exprt{extractbits_exprt{x, 16, u16}, u8},
       typecast_exprt{extractbits_exprt{x, 0, u16}, u8}},
      u16};
    REQUIRE(simplify_expr(cat, ns) == cat);

    values.insert(x, from_integer(0x12345678, u32));
    REQUIRE(evaluate(cat, values) == from_integer(0x3478, u16));
  }

  SECTION("a single integer operand becomes a typecast")
  {
    const symbol_exprt s{"s", s32};
    REQUIRE(
      simplify_expr(concatenation_exprt{{s}, u32}, ns) ==
      typecast_exprt{s, u32});
  }

  SECTION("a single floatbv operand of an integer concatenation: unchanged")
  {
    // A typecast would convert the value.
    const symbol_exprt f{"f", float_type};
    const concatenation_exprt cat{{f}, u32};
    REQUIRE(simplify_expr(cat, ns) == cat);

    values.insert(f, ieee_float_valuet::one(float_type).to_expr());
    REQUIRE(evaluate(cat, values) == from_integer(0x3f800000, u32));
  }

  SECTION("c_bool concatenation: the bits are kept")
  {
    // A typecast to c_bool would turn any non-zero value into 1.
    const unsignedbv_typet u4{4};
    const c_bool_typet c_bool_type{8};
    const concatenation_exprt constants{
      {from_integer(0, u4), from_integer(2, u4)}, c_bool_type};
    REQUIRE(simplify_expr(constants, ns) == from_integer(2, c_bool_type));

    const symbol_exprt x{"x", u8};
    const concatenation_exprt single{{x}, c_bool_type};
    REQUIRE(simplify_expr(single, ns) == single);
  }
}

TEST_CASE("Simplify typecast of extractbits keeping the bits", "[core][util]")
{
  const namespacet &ns = empty_namespace;

  const unsignedbv_typet u32{32}, u64{64};
  const signedbv_typet s32{32};
  const floatbv_typet float_type =
    ieee_float_spect::single_precision().to_type();
  fixedbv_typet fixedbv_type;
  fixedbv_type.set_width(32);
  fixedbv_type.set_integer_bits(16);
  const symbol_exprt x{"x", u64};
  replace_symbolt values;

  SECTION("between integer types: an extract of the target type")
  {
    const typecast_exprt cast{extractbits_exprt{x, 8, u32}, s32};
    REQUIRE(simplify_expr(cast, ns) == extractbits_exprt{x, 8, s32});
  }

  SECTION("from floatbv: unchanged")
  {
    const typecast_exprt cast{extractbits_exprt{x, 8, float_type}, u32};
    REQUIRE(simplify_expr(cast, ns) == cast);

    // bits [39:8] of x are 0x3f800000, the encoding of 1.0f
    values.insert(x, from_integer(0x3f80000000, u64));
    REQUIRE(evaluate(cast, values) == from_integer(1, u32));
  }

  SECTION("from fixedbv: unchanged")
  {
    const typecast_exprt cast{extractbits_exprt{x, 8, fixedbv_type}, u32};
    REQUIRE(simplify_expr(cast, ns) == cast);

    // bits [39:8] of x are 0x30000, the encoding of 3.0 with 16 fraction bits
    values.insert(x, from_integer(0x3000000, u64));
    REQUIRE(evaluate(cast, values) == from_integer(3, u32));
  }

  SECTION("to fixedbv: unchanged")
  {
    const typecast_exprt cast{extractbits_exprt{x, 8, u32}, fixedbv_type};
    REQUIRE(simplify_expr(cast, ns) == cast);

    // bits [39:8] of x are 3
    values.insert(x, from_integer(0x300, u64));
    fixedbvt three{fixedbv_spect{fixedbv_type}};
    three.from_integer(3);
    REQUIRE(evaluate(cast, values) == three.to_expr());
  }
}
