/*******************************************************************\

Module: Unit tests for casting_replace_symbolt

Author: Michael Tautschnig

\*******************************************************************/

#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <goto-programs/goto_instruction_code.h>

#include <linking/casting_replace_symbol.h>
#include <testing-utils/use_catch.h>

TEST_CASE(
  "casting_replace_symbolt converts calls in code",
  "[core][linking][casting_replace_symbol]")
{
  // as in the goto binaries that Kani writes, a function body that is still
  // code calls a function whose declaration (Rust) and definition (C) take
  // different, layout-compatible parameter types
  config.ansi_c.set_LP64();
  config.ansi_c.endianness = configt::ansi_ct::endiannesst::IS_LITTLE_ENDIAN;

  symbol_tablet symbol_table;

  const unsignedbv_typet u32{32};
  const pointer_typet u32_ptr = pointer_type(u32);
  type_symbolt some_symbol{"tag-Some", struct_typet{{{"0", u32_ptr}}}, ID_C};
  symbol_table.add(some_symbol);
  const struct_tag_typet some{some_symbol.name};
  type_symbolt option_symbol{
    "tag-Option", struct_typet{{{"Some", some}}}, ID_C};
  symbol_table.add(option_symbol);
  const struct_tag_typet option{option_symbol.name};

  // declared: unsigned f(struct Option); defined: unsigned f(unsigned *)
  const code_typet use_type{{code_typet::parametert{option}}, u32};
  const code_typet final_type{{code_typet::parametert{u32_ptr}}, u32};
  const symbol_exprt use{"f", use_type};
  const symbol_exprt final_symbol{"f", final_type};

  casting_replace_symbolt replace{symbol_table};
  replace.insert(final_symbol, final_symbol);

  const symbol_exprt argument{"o", option};
  const symbol_exprt lhs{"r", u32};
  const member_exprt unwrapped{
    member_exprt{argument, "Some", some}, "0", u32_ptr};

  SECTION("a call whose result is assigned")
  {
    exprt code = code_function_callt{lhs, use, {argument}};
    REQUIRE_FALSE(replace.replace(code));
    const code_function_callt &call = to_code_function_call(to_code(code));
    REQUIRE(call.function() == final_symbol);
    REQUIRE(call.arguments().size() == 1);
    REQUIRE(call.arguments()[0] == unwrapped);
    REQUIRE(call.lhs() == lhs);
  }

  SECTION("a call whose result is not used")
  {
    exprt code = code_expressiont{side_effect_expr_function_callt{
      use, {argument}, u32, source_locationt{}}};
    REQUIRE_FALSE(replace.replace(code));
    const auto &call = to_side_effect_expr_function_call(
      to_code_expression(to_code(code)).expression());
    REQUIRE(call.function() == final_symbol);
    REQUIRE(call.arguments()[0] == unwrapped);
  }
}

TEST_CASE(
  "casting_replace_symbolt converts the results of calls in code",
  "[core][linking][casting_replace_symbol]")
{
  config.ansi_c.set_LP64();
  config.ansi_c.endianness = configt::ansi_ct::endiannesst::IS_LITTLE_ENDIAN;

  symbol_tablet symbol_table;

  const unsignedbv_typet u32{32};
  const pointer_typet u32_ptr = pointer_type(u32);
  type_symbolt wrapper_symbol{
    "tag-Wrapper", struct_typet{{{"0", u32_ptr}}}, ID_C};
  symbol_table.add(wrapper_symbol);
  const struct_tag_typet wrapper{wrapper_symbol.name};
  type_symbolt unit_symbol{"tag-Unit", struct_typet{{}}, ID_C};
  symbol_table.add(unit_symbol);
  const struct_tag_typet unit{unit_symbol.name};

  SECTION("a struct that wraps the pointer that the definition returns")
  {
    // declared: struct Wrapper g(void); defined: unsigned *g(void)
    const symbol_exprt use{"g", code_typet{{}, wrapper}};
    const symbol_exprt final_symbol{"g", code_typet{{}, u32_ptr}};
    casting_replace_symbolt replace{symbol_table};
    replace.insert(final_symbol, final_symbol);

    const symbol_exprt lhs{"w", wrapper};
    exprt code = code_function_callt{lhs, use, {}};
    REQUIRE_FALSE(replace.replace(code));

    // the call is made once, by an assignment of its converted result
    const code_assignt &assignment = to_code_assign(to_code(code));
    REQUIRE(assignment.lhs() == lhs);
    REQUIRE(assignment.rhs().id() == ID_struct);
    REQUIRE(assignment.rhs().operands().size() == 1);
    const auto &call =
      to_side_effect_expr_function_call(assignment.rhs().operands()[0]);
    REQUIRE(call.function() == final_symbol);
    REQUIRE(call.type() == u32_ptr);
  }

  SECTION("a zero-sized result of a void function")
  {
    // declared: struct Unit h(void); defined: void h(void)
    const symbol_exprt use{"h", code_typet{{}, unit}};
    const symbol_exprt final_symbol{"h", code_typet{{}, empty_typet{}}};
    casting_replace_symbolt replace{symbol_table};
    replace.insert(final_symbol, final_symbol);

    const symbol_exprt lhs{"u", unit};
    exprt code = code_function_callt{lhs, use, {}};
    REQUIRE_FALSE(replace.replace(code));

    // the call is kept, without a left-hand side, and u gets a value
    const code_blockt &block = to_code_block(to_code(code));
    REQUIRE(block.statements().size() == 2);
    const code_function_callt &call =
      to_code_function_call(block.statements()[0]);
    REQUIRE(call.lhs().is_nil());
    REQUIRE(call.function() == final_symbol);
    REQUIRE(to_code_assign(block.statements()[1]).lhs() == lhs);
  }

  SECTION("a void function for a caller that expects an int")
  {
    // declared: unsigned k(void); defined: void k(void)
    const symbol_exprt use{"k", code_typet{{}, u32}};
    const symbol_exprt final_symbol{"k", code_typet{{}, empty_typet{}}};
    casting_replace_symbolt replace{symbol_table};
    replace.insert(final_symbol, final_symbol);

    const symbol_exprt lhs{"x", u32};
    exprt code = code_function_callt{lhs, use, {}};
    replace.replace(code);

    // the result is not made up: the call stays as it is
    const code_function_callt &call = to_code_function_call(to_code(code));
    REQUIRE(call.lhs() == lhs);
    REQUIRE(call.function() == final_symbol);
  }
}
