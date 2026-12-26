// Author: Diffblue Ltd.

/// \file Tests for macros in src/util/invariant.h

#include <testing-utils/invariant.h>
#include <testing-utils/use_catch.h>

#include <util/invariant.h>

TEST_CASE("Using the UNIMPLEMENTED macro", "[invariant]")
{
  cbmc_invariants_should_throwt invariants_throw;
  REQUIRE_THROWS_MATCHES(
    []() { UNIMPLEMENTED; }(),
    invariant_failedt,
    invariant_failure_containing("Reason: Unimplemented"));
}

TEST_CASE("Using the UNIMPLEMENTED_FEATURE macro", "[invariant]")
{
  cbmc_invariants_should_throwt invariants_throw;
  REQUIRE_THROWS_MATCHES(
    []() { UNIMPLEMENTED_FEATURE("example"); }(),
    invariant_failedt,
    invariant_failure_containing("Reason: Reached unimplemented example"));
}

TEST_CASE("Using the INVARIANT_WITH_DIAGNOSTICS macro", "[invariant]")
{
  cbmc_invariants_should_throwt invariants_throw;
  const auto fail = []()
  {
    const int value = 1;
    INVARIANT_WITH_DIAGNOSTICS(
      value == 0, "the value is zero", "value is " + std::to_string(value));
  };
  REQUIRE_THROWS_MATCHES(
    fail(),
    invariant_failedt,
    invariant_failure_containing("Condition: value == 0\n"
                                 "Reason: the value is zero\n"));
  REQUIRE_THROWS_MATCHES(
    fail(), invariant_failedt, invariant_failure_containing("value is 1"));
}

TEST_CASE("Using the PRECONDITION_WITH_DIAGNOSTICS macro", "[invariant]")
{
  cbmc_invariants_should_throwt invariants_throw;
  REQUIRE_THROWS_MATCHES(
    []()
    {
      const bool flag = false;
      PRECONDITION_WITH_DIAGNOSTICS(flag, "flag is unset");
    }(),
    invariant_failedt,
    invariant_failure_containing("Condition: flag\n"
                                 "Reason: Precondition\n"));
}
