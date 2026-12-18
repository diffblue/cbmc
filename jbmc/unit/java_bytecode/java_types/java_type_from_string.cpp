/*******************************************************************\

Module: Unit tests for java_types

Author: Diffblue Ltd.

\*******************************************************************/

#include <java_bytecode/java_types.h>
#include <testing-utils/use_catch.h>

SCENARIO("java_type_from_string", "[core][java_types]")
{
  // TODO : add more cases, the current test is not comprehensive

  GIVEN("Ljava/lang/Integer;")
  {
    const typet integer_type = java_type_from_string("Ljava/lang/Integer;");
    REQUIRE(
      integer_type ==
      java_reference_type(struct_tag_typet{"java::java.lang.Integer"}));
  }

  GIVEN("TE;")
  {
    const typet generic_type_E = java_type_from_string("TE;", "MyClass");
    REQUIRE(is_java_generic_parameter(generic_type_E));
  }

  GIVEN("Ljava/util/List<TX;>;")
  {
    const typet generic_list_type =
      java_type_from_string("Ljava/util/List<TX;>;", "java.util.List");
    REQUIRE(is_java_generic_type(generic_list_type));
  }

  GIVEN("Ljava/util/List<Ljava/lang/Integer>;")
  {
    const typet integer_list_type =
      java_type_from_string("Ljava/util/List<Ljava/lang/Integer;>;");
    REQUIRE(is_java_generic_type(integer_list_type));
  }

  GIVEN("Ljava/util/Map<TK;TV;>;")
  {
    const typet generic_struct_tag_type =
      java_type_from_string("Ljava/util/Map<TK;TV;>;", "java.util.Map");
    REQUIRE(is_java_generic_type(generic_struct_tag_type));
  }
}

SCENARIO("java_type_from_string_malformed", "[core][java_types]")
{
  GIVEN("Malformed type descriptors")
  {
    // Class files are untrusted input: each of these must be reported via
    // an exception rather than an invariant violation or a crash.
    const char *malformed[] = {
      "",
      "[",
      "[[",
      "X",
      "(I",
      "(I)",
      "(X)V",
      "(Ljava/lang/Object)V",
      "(TE)V",
      "[X",
      "L",
      "Ljava/lang/Object",
      "TE;",
      "TE",
      "<T>I"};

    for(const char *descriptor : malformed)
    {
      THEN("\"" + std::string{descriptor} + "\" is rejected")
      {
        REQUIRE_THROWS_AS(
          java_type_from_string(descriptor, ""),
          unsupported_java_class_signature_exceptiont);
      }
    }
  }
}
