// Author: Diffblue Ltd.

/// \file
/// Unit tests for pointer_expr_for_object

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/format_expr.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_expr.h>
#include <util/string_constant.h>
#include <util/symbol_table.h>

#include <solvers/flattening/pointer_logic.h>
#include <testing-utils/use_catch.h>

#include <sstream>

static std::string to_string(const exprt &expr)
{
  std::ostringstream out;
  out << format(expr);
  return out.str();
}

TEST_CASE("pointer_expr_for_object", "[core][solvers][flattening]")
{
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_x86_64();
  symbol_tablet symbol_table;
  const namespacet ns{symbol_table};

  const signedbv_typet int_type{32};
  const array_typet array_type{int_type, from_integer(4, size_type())};
  const symbol_exprt array{"array", array_type};
  const string_constantt string{"abc"};
  const auto lookup = [&](const mp_integer &object) -> const exprt *
  {
    if(object == 2)
      return &array;
    if(object == 3)
      return &string;
    return nullptr;
  };
  const pointer_typet int_pointer = pointer_type(int_type);
  const auto pointer =
    [&](std::size_t object, std::size_t offset, const pointer_typet &type)
  { return pointer_expr_for_object(object, bytest{offset}, type, lookup, ns); };

  SECTION("NULL")
  {
    REQUIRE(pointer(0, 0, int_pointer) == null_pointer_exprt{int_pointer});
  }

  SECTION("NULL plus an offset")
  {
    REQUIRE(
      pointer(0, 12, int_pointer) == plus_exprt{
                                       null_pointer_exprt{int_pointer},
                                       from_integer(12, pointer_diff_type())});
  }

  SECTION("the invalid object")
  {
    REQUIRE(
      pointer(1, 0, int_pointer) == constant_exprt{"INVALID", int_pointer});
  }

  SECTION("an unknown object")
  {
    REQUIRE(
      pointer(4, 0, int_pointer) == constant_exprt{"INVALID-4", int_pointer});
  }

  SECTION("an aligned offset into an array")
  {
    REQUIRE(
      pointer(2, 8, int_pointer) ==
      address_of_exprt{
        index_exprt{array, from_integer(2, array_type.index_type())}});
  }

  const auto char_address = [](const exprt &object) {
    return typecast_exprt{address_of_exprt{object}, pointer_type(char_type())};
  };

  SECTION("a misaligned offset into an array")
  {
    REQUIRE(
      pointer(2, 2, int_pointer) ==
      typecast_exprt{
        plus_exprt{char_address(array), from_integer(2, pointer_diff_type())},
        int_pointer});
  }

  SECTION("a void pointer with an offset is treated as a char pointer")
  {
    // byte 1 of array[1]
    const pointer_typet void_pointer = pointer_type(void_type());
    REQUIRE(
      pointer(2, 5, void_pointer) ==
      typecast_exprt{
        plus_exprt{
          char_address(
            index_exprt{array, from_integer(1, array_type.index_type())}),
          from_integer(1, pointer_diff_type())},
        void_pointer});
  }

  SECTION("a string constant is shortened by the offset")
  {
    const exprt result = pointer(3, 1, pointer_type(char_type()));
    REQUIRE(result.id() == ID_typecast);
    const exprt &address = to_typecast_expr(result).op();
    REQUIRE(address.id() == ID_address_of);
    const exprt &rest = to_address_of_expr(address).object();
    REQUIRE(rest.id() == ID_array);
    REQUIRE(rest.operands().size() == 3);
    CHECK(to_string(rest) == "{ 98, 99, 0 }");
  }

  SECTION("a pointee type without a size")
  {
    const pointer_typet unsized_pointer =
      pointer_type(array_typet{char_type(), nil_exprt{}});
    REQUIRE(
      pointer(2, 0, unsized_pointer) ==
      typecast_exprt{address_of_exprt{array}, unsized_pointer});
    REQUIRE(
      pointer(2, 3, unsized_pointer) ==
      typecast_exprt{
        plus_exprt{char_address(array), from_integer(3, pointer_diff_type())},
        unsized_pointer});
  }
}
