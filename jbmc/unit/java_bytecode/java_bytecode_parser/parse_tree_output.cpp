/*******************************************************************\

Module: Unit tests for showing a Java bytecode parse tree

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for showing a Java bytecode parse tree

#include <util/arith_tools.h>
#include <util/std_expr.h>
#include <util/string_constant.h>

#include <java_bytecode/bytecode_info.h>
#include <java_bytecode/java_bytecode_parse_tree.h>
#include <java_bytecode/java_types.h>
#include <testing-utils/use_catch.h>

#include <sstream>

/// Add an instruction \p bytecode with operand \p arg to \p method.
static void add_instruction(
  java_bytecode_parse_treet::methodt &method,
  const u8 bytecode,
  const exprt &arg)
{
  java_bytecode_parse_treet::instructiont &instruction =
    method.add_instruction();
  instruction.address = method.instructions.size() - 1;
  instruction.bytecode = bytecode;
  instruction.args.push_back(arg);
}

SCENARIO(
  "java_bytecode_parse_tree_output",
  "[core][java_bytecode][java_bytecode_parse_tree]")
{
  GIVEN("Instructions with class and array types as operands")
  {
    // The parse tree has no symbols for these classes.
    java_bytecode_parse_treet::methodt method;
    method.name = "m";
    method.descriptor = "()V";
    add_instruction(
      method, BC_new, type_exprt{java_classname("java/lang/Object")});
    add_instruction(
      method, BC_anewarray, type_exprt{java_classname("java/lang/String")});
    add_instruction(method, BC_checkcast, type_exprt{java_classname("[I")});
    add_instruction(
      method, BC_checkcast, type_exprt{java_classname("[[Ljava/lang/String;")});
    add_instruction(method, BC_ldc, type_exprt{java_classname("[[J")});

    THEN("They are shown as names of classes and Java array types")
    {
      std::ostringstream out;
      method.output(out);
      REQUIRE(
        out.str() ==
        "  m : ()V\n"
        "  {\n"
        "    0: new java.lang.Object\n"
        "    1: anewarray java.lang.String\n"
        "    2: checkcast int[]\n"
        "    3: checkcast java.lang.String[][]\n"
        "    4: ldc long[][]\n"
        "  }\n"
        "\n"
        "  Locals:\n"
        "\n");
    }
  }

  GIVEN("Instructions with unsigned numbers as operands")
  {
    java_bytecode_parse_treet::methodt method;
    method.name = "m";
    method.descriptor = "()V";
    // As the parser creates them for a branch target, a local variable index
    // and the index of a wide instruction.
    add_instruction(method, BC_goto, from_integer(65, unsignedbv_typet{16}));
    add_instruction(method, BC_iload, from_integer(10, unsignedbv_typet{8}));
    add_instruction(method, BC_iload, from_integer(0, unsignedbv_typet{16}));

    THEN("They are shown as numbers")
    {
      std::ostringstream out;
      method.output(out);
      REQUIRE(
        out.str() ==
        "  m : ()V\n"
        "  {\n"
        "    0: goto 65\n"
        "    1: iload 10\n"
        "    2: iload 0\n"
        "  }\n"
        "\n"
        "  Locals:\n"
        "\n");
    }
  }

  GIVEN("Instructions with operands that expr2java does not know")
  {
    java_bytecode_parse_treet::methodt method;
    method.name = "m";
    method.descriptor = "()V";
    add_instruction(
      method,
      BC_getstatic,
      fieldref_exprt{
        java_reference_array_type(java_classname("java/lang/String")),
        "f",
        "java::pkg.C"});
    add_instruction(method, BC_newarray, type_exprt{typet{ID_bool}});
    add_instruction(method, BC_newarray, type_exprt{typet{ID_int}});
    exprt call_site{"invokedynamic"};
    call_site.type() = java_method_typet{
      {java_method_typet::parametert{java_int_type()}},
      java_reference_type(java_classname("java/lang/Runnable"))};
    add_instruction(method, BC_invokedynamic, call_site);

    THEN("They are shown in Java syntax")
    {
      std::ostringstream out;
      method.output(out);
      REQUIRE(
        out.str() ==
        "  m : ()V\n"
        "  {\n"
        "    0: getstatic pkg.C.f : java.lang.String[]\n"
        "    1: newarray boolean\n"
        "    2: newarray int\n"
        "    3: invokedynamic (int) -> java.lang.Runnable\n"
        "  }\n"
        "\n"
        "  Locals:\n"
        "\n");
    }
  }

  GIVEN("Annotations")
  {
    java_bytecode_parse_treet::annotationt marker;
    marker.type = java_reference_type(java_classname("Marker"));

    java_bytecode_parse_treet::annotationt values;
    values.type = java_reference_type(java_classname("pkg/Values"));
    values.element_value_pairs.resize(3);
    values.element_value_pairs[0].element_name = "stringValue";
    values.element_value_pairs[0].value = string_constantt{"text"};
    values.element_value_pairs[1].element_name = "classValue";
    values.element_value_pairs[1].value =
      symbol_exprt::typeless("Ljava/lang/String;");
    values.element_value_pairs[2].element_name = "intArray";
    values.element_value_pairs[2].value = array_exprt{
      {from_integer(1, java_int_type()), from_integer(2, java_int_type())},
      array_typet{typet{}, exprt{}}};

    THEN("They are shown with the names of their classes")
    {
      std::ostringstream marker_out;
      marker.output(marker_out);
      REQUIRE(marker_out.str() == "@Marker");

      std::ostringstream values_out;
      values.output(values_out);
      REQUIRE(
        values_out.str() ==
        "@pkg.Values(\"stringValue\"=\"text\", "
        "\"classValue\"=Ljava/lang/String;, \"intArray\"={ 1, 2 })");
    }
  }
}
