/*******************************************************************\
 Module: Unit tests for variable/sensitivity/abstract_object::merge
 Author: DiffBlue Limited
\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/interval.h>

#include <testing-utils/use_catch.h>

#define V(X) (bvrep2integer(X.get(ID_value).c_str(), 32, true))
#define V_(X) (bvrep2integer(X.c_str(), 32, true))
#define CEV(X) (from_integer(mp_integer(X), signedbv_typet(32)))

SCENARIO("add interval domain", "[core][analyses][interval][add]")
{
  GIVEN("Two simple signed intervals")
  {
    WHEN("Both are positive [2,4]+[6,8]")
    {
      constant_interval_exprt left(CEV(2), CEV(4));
      constant_interval_exprt right(CEV(6), CEV(8));

      constant_interval_exprt result =
        constant_interval_exprt::plus(left, right);

      THEN("Domain is consistent")
      {
        REQUIRE(V(left.get_lower()) == 2);
        REQUIRE(V(left.get_upper()) == 4);
        REQUIRE(V(right.get_lower()) == 6);
        REQUIRE(V(right.get_upper()) == 8);
      }

      THEN("The result is [8, 12]")
      {
        REQUIRE(V(result.get_lower()) == 8);
        REQUIRE(V(result.get_upper()) == 12);
      }

      AND_WHEN("Incrementing the interval")
      {
        const auto incremented = left.increment();

        THEN("The result is correct")
        {
          REQUIRE(V(incremented.get_lower()) == 3);
          REQUIRE(V(incremented.get_upper()) == 5);
        }
      }
    }

    WHEN("One contains infinite [2,4]+[6,INF]")
    {
      constant_interval_exprt left(CEV(2), CEV(4));
      constant_interval_exprt right(
        CEV(6), max_value_exprt(signedbv_typet(32)));

      constant_interval_exprt result =
        constant_interval_exprt::plus(left, right);

      THEN("Domain is consistent")
      {
        REQUIRE(V(left.get_lower()) == 2);
        REQUIRE(V(left.get_upper()) == 4);
        REQUIRE(V(right.get_lower()) == 6);
        REQUIRE(right.has_no_upper_bound());
      }

      CAPTURE(result);

      THEN("The result is [8, MAX]")
      {
        REQUIRE(V(result.get_lower()) == 8);
        REQUIRE(result.has_no_upper_bound());
      }
    }

    WHEN("Both contain infinite [2,INF]+[6,INF]")
    {
      constant_interval_exprt left(CEV(2), max_value_exprt(signedbv_typet(32)));
      constant_interval_exprt right(
        CEV(6), max_value_exprt(signedbv_typet(32)));

      constant_interval_exprt result =
        constant_interval_exprt::plus(left, right);

      THEN("Domain is consistent")
      {
        REQUIRE(V(left.get_lower()) == 2);
        REQUIRE(left.has_no_upper_bound());
        REQUIRE(V(right.get_lower()) == 6);
        REQUIRE(right.has_no_upper_bound());
      }

      CAPTURE(result);

      THEN("The result is [8, MAX]")
      {
        REQUIRE(V(result.get_lower()) == 8);
        REQUIRE(result.has_no_upper_bound());
      }
    }
  }
}

SCENARIO(
  "add interval domain: bounds that wrap around",
  "[core][analyses][interval][add]")
{
  const signedbv_typet int_type{32};
  const mp_integer int_max = int_type.largest();
  const mp_integer int_min = int_type.smallest();

  GIVEN("Only the upper bound of the sum overflows: [1, INT_MAX] + [1, 1]")
  {
    const constant_interval_exprt left{CEV(1), CEV(int_max)};
    const constant_interval_exprt one =
      constant_interval_exprt::singleton(CEV(1));
    THEN("The result is the whole range")
    {
      REQUIRE(constant_interval_exprt::plus(left, one).is_top());
      REQUIRE(left.increment().is_top());
    }
  }

  GIVEN("Both bounds of the sum overflow: [INT_MAX, INT_MAX] + [1, 2]")
  {
    const constant_interval_exprt left =
      constant_interval_exprt::singleton(CEV(int_max));
    const constant_interval_exprt right{CEV(1), CEV(2)};
    THEN("The bounds wrap around to [INT_MIN, INT_MIN + 1]")
    {
      const auto result = constant_interval_exprt::plus(left, right);
      REQUIRE(V(result.get_lower()) == int_min);
      REQUIRE(V(result.get_upper()) == int_min + 1);
    }
  }

  GIVEN("A bound overflows and the other one is unbounded: [INT_MAX, MAX] + 1")
  {
    const constant_interval_exprt left{CEV(int_max), max_value_exprt{int_type}};
    const constant_interval_exprt one =
      constant_interval_exprt::singleton(CEV(1));
    THEN("The result is the whole range")
    {
      REQUIRE(constant_interval_exprt::plus(left, one).is_top());
    }
  }

  GIVEN("An unsigned sum whose upper bound overflows: [0, UINT_MAX] + [1, 1]")
  {
    const unsignedbv_typet unsigned_type{32};
    const constant_interval_exprt left{
      from_integer(0, unsigned_type), unsigned_type.largest_expr()};
    const constant_interval_exprt one =
      constant_interval_exprt::singleton(from_integer(1, unsigned_type));
    THEN("The result is the whole range")
    {
      REQUIRE(constant_interval_exprt::plus(left, one).is_top());
    }
  }

  GIVEN("The negation of INT_MIN: -[INT_MIN, 0] and [0, 0] - [INT_MIN, 0]")
  {
    const constant_interval_exprt operand{CEV(int_min), CEV(0)};
    const constant_interval_exprt zero =
      constant_interval_exprt::singleton(CEV(0));
    THEN("The result is the whole range")
    {
      REQUIRE(operand.unary_minus().is_top());
      REQUIRE(zero.minus(operand).is_top());
    }
  }
}
