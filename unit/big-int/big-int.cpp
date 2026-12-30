/*******************************************************************\

Module: Unit test for big-int

Author: Daniel Kroening

\*******************************************************************/

#include <testing-utils/use_catch.h>

#include <string>

#include <big-int/bigint.hh>

// =====================================================================
// Printing and reading bignums.
// =====================================================================

static std::string to_string(BigInt const &x, unsigned base = 10)
{
  const std::size_t len = x.digits(base) + 2;
  std::vector<char> dest(len, 0);
  const char *s = x.as_string(dest.data(), len, base);
  return std::string(s);
}

static bool read(const std::string &input, BigInt &x, unsigned base = 10)
{
  return x.scan(input.c_str(), base) == input.c_str() + input.size();
}

TEST_CASE("arbitrary precision integers", "[core][big-int][bigint]")
{
  // =====================================================================
  // Simple tests.
  // =====================================================================
  // Good when something basic is broken an must be debugged.
  SECTION("simple tests")
  {
    REQUIRE(to_string(BigInt(0xFFFFFFFFu)) == "4294967295");
    REQUIRE(
      to_string(BigInt(0xFFFFFFFFu), 2) == "11111111111111111111111111111111");
    REQUIRE(
      to_string(BigInt("123456789012345678901234567890")) ==
      "123456789012345678901234567890");

    REQUIRE(
      to_string(
        BigInt("99999999999999999999999999999999", 10) /
        BigInt("999999999999999999999999", 10)) == "100000000");
    REQUIRE(
      to_string(
        BigInt("99999999999999999999999999999999", 10) %
        BigInt("999999999999999999999999", 10)) == "99999999");

    // Divisors with at least two digits whose most significant digit is the
    // largest digit value: the scale factor used to normalise the divisor
    // used to be computed as base / (1 + digit) in onedig_t, where the
    // addition wrapped around to zero. Dividing by it trapped on x86, and
    // produced wrong results on AArch64.
    REQUIRE(
      to_string(
        BigInt("ffffffffffffffff0000000000000000", 16) /
          BigInt("ffffffffffffffff", 16),
        16) == "10000000000000000");
    REQUIRE(
      to_string(
        BigInt("100000000000000000000000000", 16) %
          BigInt("ffffffffffffffff", 16),
        16) == "10000000000");
    BigInt quotient("1fffffffffffffffe0000000000000000", 16);
    quotient /= BigInt("ffffffffffffffff", 16);
    REQUIRE(to_string(quotient, 16) == "20000000000000000");
    BigInt remainder("1fffffffffffffffe0000000000000005", 16);
    remainder %= BigInt("ffffffffffffffff", 16);
    REQUIRE(to_string(remainder) == "5");
    // BigInt::div has its own implementation of the scaled division:
    // operator/ and operator% use operator/= and operator%= instead.
    BigInt::divisiont qr = BigInt::div(
      BigInt("100000000000000000000000005", 16),
      BigInt("ffffffffffffffff", 16));
    REQUIRE(to_string(qr.quotient, 16) == "10000000000");
    REQUIRE(to_string(qr.remainder, 16) == "10000000005");
    qr = BigInt::div(
      BigInt("-100000000000000000000000005", 16),
      BigInt("-ffffffffffffffff", 16));
    REQUIRE(to_string(qr.quotient, 16) == "10000000000");
    REQUIRE(to_string(qr.remainder, 16) == "-10000000005");

    BigInt t(100);
    t -= 300;
    REQUIRE(to_string(t) == "-200");

    BigInt r = BigInt(-124) + 124;
    REQUIRE(to_string(r) == "0");
    REQUIRE(BigInt(0) <= r);

    BigInt i(1);
    for(int j = 0; j < 1000; j++)
      i += 100000000;
    REQUIRE(to_string(i) == "100000000001");

    for(int j = 0; j < 2000; j++)
      i -= 100000000;
    REQUIRE(to_string(i) == "-99999999999");

    for(int j = 0; j < 1000; j++)
      i += 100000000;
    REQUIRE(to_string(i) == "1");
  }

  // BigInt::scan used to return without normalising the value when it
  // stopped at a character that is no digit in the base. Scanning a zero
  // then yielded a digit string of length one, which compared unequal to 0.
  SECTION("scanning up to a character that is no digit")
  {
    BigInt x;
    const char *const s = "0g";
    REQUIRE(x.scan(s, 16) == s + 1);
    REQUIRE(x.is_zero());
    REQUIRE(x == 0);
    REQUIRE(to_string(x) == "0");

    const BigInt y{"-0;"};
    REQUIRE(y.is_zero());
    REQUIRE(y.is_positive());
    REQUIRE(y == 0);

    const BigInt z{"-0012x"};
    REQUIRE(z == -12);
  }

  // =====================================================================
  // Compound assignment with an operand equal to the left-hand side.
  // =====================================================================
  // Self-aliased operands (x += x) are not supported and abort at
  // runtime: operator+= and operator-= pass the operand's digit buffer
  // into add(), which resizes (and possibly frees) this->digit before
  // reading that buffer. The tests below use a distinct copy of the
  // operand, which is the supported spelling; they still exercise the
  // buffer growth in add() with equal-length operands.
  SECTION("compound assignment with equal operands")
  {
    // Scanning from a string produces a buffer without spare capacity:
    // 2^192 - 1 occupies six 32-bit digits, the doubled value needs
    // seven, forcing the reallocation inside add().
    BigInt x("6277101735386680763835789423207666416102355444464034512895");
    const BigInt x_copy(x);
    x += x_copy;
    REQUIRE(
      to_string(x) ==
      "12554203470773361527671578846415332832204710888928069025790");

    BigInt y("6277101735386680763835789423207666416102355444464034512895");
    const BigInt y_copy(y);
    y -= y_copy;
    REQUIRE(y.is_zero());

    // Squaring through a copy of the operand; z *= z would abort.
    BigInt z("18446744073709551616"); // 2^64
    const BigInt z_copy(z);
    z *= z_copy;
    REQUIRE(to_string(z) == "340282366920938463463374607431768211456");

    // Division and remainder with equal operands take the
    // value-equality fast path; w /= w and v %= v would abort.
    BigInt w("340282366920938463463374607431768211456"); // 2^128
    const BigInt w_copy(w);
    w /= w_copy;
    REQUIRE(to_string(w) == "1");

    BigInt v("340282366920938463463374607431768211456");
    const BigInt v_copy(v);
    v %= v_copy;
    REQUIRE(v.is_zero());
  }

  // =====================================================================
  // Combined division/remainder.
  // =====================================================================
  // BigInt::div used to compute the quotient from the divisor instead of
  // the dividend when the dividend exceeded 64 bits and the divisor fit a
  // single digit (32 bits).
  SECTION("combined division/remainder with single-digit divisor")
  {
    const BigInt dividend = pow(BigInt{2}, 89) - 1;
    const BigInt divisor{97};

    BigInt::divisiont qr = BigInt::div(dividend, divisor);
    REQUIRE(to_string(qr.quotient) == "6381134223120516880923320");
    REQUIRE(to_string(qr.remainder) == "71");
    REQUIRE(qr.quotient * divisor + qr.remainder == dividend);

    // Negative dividend: truncated division, remainder takes the
    // dividend's sign.
    qr = BigInt::div(-dividend, divisor);
    REQUIRE(to_string(qr.quotient) == "-6381134223120516880923320");
    REQUIRE(to_string(qr.remainder) == "-71");
    REQUIRE(qr.quotient * divisor + qr.remainder == -dividend);

    // Negative divisor: the quotient flips sign, the remainder keeps
    // the dividend's sign.
    qr = BigInt::div(dividend, -divisor);
    REQUIRE(to_string(qr.quotient) == "-6381134223120516880923320");
    REQUIRE(to_string(qr.remainder) == "71");
    REQUIRE(qr.quotient * -divisor + qr.remainder == dividend);

    // Both negative: the quotient is positive, the remainder keeps the
    // dividend's sign.
    qr = BigInt::div(-dividend, -divisor);
    REQUIRE(to_string(qr.quotient) == "6381134223120516880923320");
    REQUIRE(to_string(qr.remainder) == "-71");
    REQUIRE(qr.quotient * -divisor + qr.remainder == -dividend);

    // Zero remainder exercises the remainder.length = 0 path.
    qr = BigInt::div(dividend * divisor, divisor);
    REQUIRE(qr.quotient == dividend);
    REQUIRE(qr.remainder.is_zero());

    // A divisor of more than one digit exercises the long-division
    // branch, which is otherwise only tested via operator/= and
    // operator%= that have separate copies of that code.
    const BigInt divisor2 = pow(BigInt{2}, 41) + 3;
    qr = BigInt::div(dividend, divisor2);
    REQUIRE(to_string(qr.quotient) == "281474976710272");
    REQUIRE(to_string(qr.remainder) == "1151");
    REQUIRE(qr.quotient * divisor2 + qr.remainder == dividend);
  }

  // BigInt::div used to read past the end of the output operands' buffers
  // when growing them. Only address sanitizer detects such a read.
  SECTION("combined division/remainder growing the output operands")
  {
    // BigInt::div starts from default-constructed results, which hold fewer
    // digits than the quotient in the first case and the remainder in the
    // second one.
    const BigInt dividend = pow(BigInt{2}, 1000) - 1;
    const BigInt divisor = pow(BigInt{2}, 70) + 5;
    BigInt::divisiont qr = BigInt::div(dividend, divisor);
    REQUIRE(qr.quotient * divisor + qr.remainder == dividend);
    REQUIRE(qr.remainder < divisor);

    const BigInt divisor2 = pow(BigInt{2}, 300) + 5;
    const BigInt dividend2 = pow(BigInt{2}, 301) + pow(BigInt{2}, 250) + 13;
    qr = BigInt::div(dividend2, divisor2);
    REQUIRE(to_string(qr.quotient) == "2");
    REQUIRE(qr.remainder == pow(BigInt{2}, 250) + 3);
  }

  // modinv is the only in-tree caller of BigInt::div.
  SECTION("modular inverse")
  {
    REQUIRE(to_string(modinv(BigInt{3}, BigInt{7})) == "5");

    // The first step of the Euclidean algorithm uses the long-division
    // branch of BigInt::div.
    const BigInt m = pow(BigInt{2}, 127) - 1;
    const BigInt a = pow(BigInt{3}, 50);
    const BigInt inverse = modinv(a, m);
    REQUIRE(inverse > 0);
    REQUIRE(inverse < m);
    REQUIRE((inverse * a) % m == 1);
  }

  // BigInt::div used to determine the sign of the quotient of operands of
  // equal magnitude from the divisor only, and BigInt::div and operator/=
  // returned 1 for 0 / 0.
  SECTION("combined division/remainder with operands of equal magnitude")
  {
    const BigInt five{5};
    const BigInt large = pow(BigInt{2}, 100);
    for(const BigInt &magnitude : {five, large})
    {
      for(int sign_x : {1, -1})
      {
        for(int sign_y : {1, -1})
        {
          const BigInt x = magnitude * sign_x;
          const BigInt y = magnitude * sign_y;
          const BigInt::divisiont qr = BigInt::div(x, y);
          INFO(
            "magnitude " << to_string(magnitude) << ", sign_x " << sign_x
                         << ", sign_y " << sign_y);
          REQUIRE(to_string(qr.quotient) == std::to_string(sign_x * sign_y));
          REQUIRE(qr.remainder.is_zero());
        }
      }
    }

    // Division by zero is an error, and leaves both results zero.
    const BigInt::divisiont qr = BigInt::div(BigInt{0}, BigInt{0});
    REQUIRE(qr.quotient.is_zero());
    REQUIRE(qr.remainder.is_zero());

    // operator/= and operator%= leave the dividend unchanged. With the
    // BigInt::div call above, this prints "Division by zero." three times,
    // as expected. For operator%=, the fix only adds that diagnostic, which
    // this test does not check: 0 %= 0 already yielded 0.
    BigInt q{0};
    q /= BigInt{0};
    REQUIRE(q.is_zero());
    BigInt r{0};
    r %= BigInt{0};
    REQUIRE(r.is_zero());
  }

  // =====================================================================
  // Test cases from the clisp test suite in number.tst.
  // =====================================================================

  // I took those test cases in number.tst from file
  //
  //  clisp-1998-09-09/tests/number.tst
  //
  // in clispsrc.tar.gz. From the README file in that directory:
  /*

  This directory contains a test suite for testing Common Lisp (CLtL1)
  implementations.

  In its original version it was built by

      Horst Friedrich, ISST of FhG         <horst.friedrich@isst.fhg.de>
      Ingo Mohr, ISST of FhG               <ingo.mohr@isst.fhg.de>
      Ulrich Kriegel, ISST of FhG          <ulrich.kriegel@isst.fhg.de>
      Windfried Heicking, ISST of FhG      <winfried.heicking@isst.fhg.de>
      Rainer Rosenmueller, ISST of FhG     <rainer.rosenmueller@isst.fhg.de>

  at

      Institut für Software- und Systemtechnik der Fraunhofer-Gesellschaft
      (Fraunhofer Institute for Software Engineering and Systems Engineering)
      Kurstraße 33
    D-10117 Berlin
      Germany

  for their Common Lisp implementation named XCL.

  What you see here is a version adapted to CLISP and AKCL by

      Bruno Haible              <haible@ma2s2.mathematik.uni-karlsruhe.de>
  */

  // Actually I have no idea what principles directed the choice of test
  // cases and what they are worth. Nevertheless it makes me feel better
  // when BigInt comes to the same results as a Common Lisp should. Note
  // that Lisp uses a floored divide operator which means that the
  // quotient is rounded towards negative infinity. The remainder has to
  // be adjusted accordingly.

  // Each test is operator op1 op2 result [result2]. Everything is white
  // space delimited with line breaks meaning nothing special. Read
  // operator and operands, compute, compare with expected result and
  // complain if not.
  SECTION("clisp tests")
  {
    const std::vector<std::string> number_tst = {
#include "number.tst" // IWYU pragma: keep
    };

    for(std::size_t i = 0; i < number_tst.size(); i += 4)
    {
      const std::string op = number_tst[i];
      REQUIRE(!op.empty());

      BigInt a, b, r, er;
      REQUIRE(read(number_tst[i + 1], a));
      REQUIRE(read(number_tst[i + 2], b));
      REQUIRE(read(number_tst[i + 3], er));

      switch(op[0])
      {
      case '+':
        r = a + b;
        REQUIRE(r == er);
        break;
      case '-':
        r = a - b;
        REQUIRE(r == er);
        break;
      case '*':
        r = a * b;
        REQUIRE(r == er);
        break;
      case '/':
      {
        // These lines also have a remainder.
        REQUIRE(i + 4 < number_tst.size());
        BigInt em;
        REQUIRE(read(number_tst[i + 4], em));
        ++i;

        r = a / b;
        BigInt m = a % b;
        // The test-data from the Lisp testsuite are assuming
        // floored divide. Fix the results accordingly.
        if(!m.is_zero() && a.is_positive() != b.is_positive())
        {
          r -= 1;
          m += b;
        }
        REQUIRE(r == er);
        REQUIRE(m == em);

        // Also try the method returning both.
        BigInt::divisiont qr = BigInt::div(a, b);
        // Again, transform to floored divide.
        if(!qr.remainder.is_zero() && a.is_positive() != b.is_positive())
        {
          qr.quotient -= 1;
          qr.remainder += b;
        }
        REQUIRE(qr.quotient == er);
        REQUIRE(qr.remainder == em);
      }
      }
    }
  }

  // =====================================================================
  // Integer roots.
  // =====================================================================
  SECTION("integer roots")
  {
    BigInt N(2);
    N *= pow(BigInt(100), 1000);

    REQUIRE(
      to_string(sqrt(N)) ==
      "141421356237309504880168872420969807856967187537694807317667973799073247"
      "846210703885038753432764157273501384623091229702492483605585073721264412"
      "149709993583141322266592750559275579995050115278206057147010955997160597"
      "027453459686201472851741864088919860955232923048430871432145083976260362"
      "799525140798968725339654633180882964062061525835239505474575028775996172"
      "983557522033753185701135437460340849884716038689997069900481503054402779"
      "031645424782306849293691862158057846311159666871301301561856898723723528"
      "850926486124949771542183342042856860601468247207714358548741556570696776"
      "537202264854470158588016207584749226572260020855844665214583988939443709"
      "265918003113882464681570826301005948587040031864803421948972782906410450"
      "726368813137398552561173220402450912277002269411275736272804957381089675"
      "040183698683684507257993647290607629969413804756548237289971803268024744"
      "206292691248590521810044598421505911202494413417285314781058036033710773"
      "09182869314710171111683916581726889419758716582152128229518488472");
  }

  // =====================================================================
  // Tests for floorPow2
  // =====================================================================
  // Tests floorPow2, pow and setPower2
  SECTION("floorPow2")
  {
    BigInt N;
    BigInt M;

    for(unsigned i = 0; i < 512; ++i)
    {
      unsigned x = 512 - i;
      N = pow(BigInt(2), x);
      M.setPower2(x);

      REQUIRE(N == M);

      REQUIRE(N.floorPow2() == x);

      N -= 1;
      REQUIRE(N.floorPow2() == x - 1);

      N += 2;
      REQUIRE(N.floorPow2() == x);
    }

    N = pow(BigInt(2), 0); // 1
    M.setPower2(0);

    REQUIRE(N == M);

    REQUIRE(N.floorPow2() == 0);

    N -= 1; // 0
    REQUIRE(N.floorPow2() == 0);

    N += 2; // 2
    REQUIRE(N.floorPow2() == 1);
  }
}

// =====================================================================
// Conversion from and to text in all bases.
// =====================================================================

// Digits of x in base b, computed by repeated division instead of
// BigInt::as_string.
static std::string reference_to_string(BigInt x, unsigned b)
{
  if(x.is_zero())
    return "0";
  const bool negative = x.is_negative();
  if(negative)
    x.negate();
  std::string reversed;
  while(!x.is_zero())
  {
    const unsigned d = static_cast<unsigned>((x % b).to_ulong());
    reversed += static_cast<char>(d < 10 ? '0' + d : 'A' + d - 10);
    x /= b;
  }
  if(negative)
    reversed += '-';
  return std::string(reversed.rbegin(), reversed.rend());
}

// Value of the digits in s in base b, computed by multiplication and
// addition instead of BigInt::scan.
static BigInt reference_from_string(const std::string &s, unsigned b)
{
  BigInt x;
  for(const char c : s)
  {
    x *= b;
    if(c >= '0' && c <= '9')
      x += c - '0';
    else if(c >= 'a' && c <= 'z')
      x += c - 'a' + 10;
    else
      x += c - 'A' + 10;
  }
  return x;
}

TEST_CASE(
  "conversion of arbitrary precision integers from and to text",
  "[core][big-int][bigint]")
{
  // Values around the boundaries of digits (32 bits) and of the largest
  // powers of the bases that fit into a digit, e.g., 10^9 and 10^18.
  std::vector<BigInt> values;
  for(unsigned bits : {0u, 1u, 5u, 31u, 32u, 33u, 63u, 64u, 65u, 96u, 160u})
  {
    const BigInt power = pow(BigInt{2}, bits);
    values.push_back(power - 1);
    values.push_back(power);
    values.push_back(power + 1);
  }
  for(unsigned base = 3; base <= 36; ++base)
  {
    for(unsigned exponent : {6u, 9u, 13u, 18u, 20u, 27u})
    {
      const BigInt power = pow(BigInt{base}, exponent);
      values.push_back(power - 1);
      values.push_back(power);
      values.push_back(power + 1);
    }
  }
  // Mixed patterns, also with runs of zero digits in the middle.
  values.push_back(BigInt{"123456789012345678901234567890"});
  values.push_back(pow(BigInt{2}, 200) + pow(BigInt{2}, 37) + 12345);
  values.push_back(pow(BigInt{10}, 50) + 7);
  values.push_back(pow(BigInt{3}, 300));

  SECTION("all bases, both signs")
  {
    for(const BigInt &magnitude : values)
    {
      for(int sign : {1, -1})
      {
        const BigInt x = magnitude * sign;
        for(unsigned base = 2; base <= 36; ++base)
        {
          const std::string expected = reference_to_string(x, base);
          INFO("base " << base << ", value " << expected);
          REQUIRE(to_string(x, base) == expected);

          BigInt y;
          REQUIRE(read(expected, y, base));
          REQUIRE(y == x);

          // Reading ignores the case of letters.
          std::string lower = expected;
          for(char &c : lower)
          {
            if(c >= 'A' && c <= 'Z')
              c = static_cast<char>(c - 'A' + 'a');
          }
          BigInt z;
          REQUIRE(read(lower, z, base));
          REQUIRE(z == x);
        }
      }
    }
  }

  SECTION("zero")
  {
    for(unsigned base = 2; base <= 36; ++base)
    {
      INFO("base " << base);
      REQUIRE(to_string(BigInt{0}, base) == "0");
      REQUIRE(to_string(-BigInt{0}, base) == "0");
      for(const std::string s : {"0", "000", "-0", "+00"})
      {
        BigInt x;
        REQUIRE(read(s, x, base));
        REQUIRE(x.is_zero());
        REQUIRE(x.is_positive());
      }
    }
  }

  SECTION("leading zeros and signs")
  {
    for(unsigned base = 2; base <= 36; ++base)
    {
      INFO("base " << base);
      BigInt x;
      REQUIRE(read("+0001", x, base));
      REQUIRE(x == 1);
      BigInt y;
      REQUIRE(read("-00000000000000000000000000000000000000001", y, base));
      REQUIRE(y == -1);
      const std::string many_zeros(1000, '0');
      BigInt z;
      REQUIRE(read(many_zeros + "10", z, base));
      REQUIRE(z == base);
    }
  }

  SECTION("scanning stops at the first character that is no digit")
  {
    for(unsigned base = 2; base <= 36; ++base)
    {
      INFO("base " << base);
      // The first character that is no digit in the base.
      const char stop = base <= 10 ? static_cast<char>('0' + base)
                                   : static_cast<char>('A' + base - 10);
      const std::string s = std::string{"11"} + stop + "1";
      BigInt x;
      REQUIRE(x.scan(s.c_str(), base) == s.c_str() + 2);
      REQUIRE(x == base + 1);
      for(const char *t : {"1 1", "1-1", "1_1", "1;1", "1@1", "1[1", "1`1"})
      {
        BigInt y;
        REQUIRE(y.scan(t, base) == t + 1);
        REQUIRE(y == 1);
      }
    }
  }

  SECTION("scanning onto a value")
  {
    // scan_on multiplies the value by base^n for n digits and adds their
    // value.
    for(unsigned base = 2; base <= 36; ++base)
    {
      for(const BigInt &initial : {BigInt{7}, pow(BigInt{2}, 100) + 5})
      {
        const std::string digits = reference_to_string(values.back(), base);
        BigInt x = initial;
        REQUIRE(
          x.scan_on(digits.c_str(), base) == digits.c_str() + digits.size());
        REQUIRE(
          x == initial * pow(BigInt{base}, digits.size()) + values.back());
      }
    }
  }

  SECTION("buffer sizes")
  {
    for(const BigInt &x : {pow(BigInt{2}, 70) + 3, -pow(BigInt{10}, 30)})
    {
      for(unsigned base = 2; base <= 36; ++base)
      {
        INFO("base " << base);
        const std::string expected = reference_to_string(x, base);
        // Room for the digits, the sign and the terminating zero.
        const unsigned size = static_cast<unsigned>(expected.size() + 1);
        std::vector<char> buffer(size + 1);
        const char *s = x.as_string(buffer.data(), size, base);
        REQUIRE(s == buffer.data());
        REQUIRE(std::string{s} == expected);
        REQUIRE(x.as_string(buffer.data(), size - 1, base) == nullptr);
        s = x.as_string(buffer.data(), size + 1, base);
        REQUIRE(s == buffer.data() + 1);
        REQUIRE(std::string{s} == expected);
      }
    }
  }

  SECTION("large values")
  {
    // 2^100001 - 1 in all power-of-two bases: 100001 bits are
    // 1 + 2 * 50000 = 2 + 3 * 33333 = 1 + 4 * 25000 = 1 + 5 * 20000 bits.
    const BigInt ones = pow(BigInt{2}, 100001) - 1;
    const std::string binary(100001, '1');
    const std::string base4 = "1" + std::string(50000, '3');
    const std::string octal = "3" + std::string(33333, '7');
    const std::string hex = "1" + std::string(25000, 'F');
    const std::string base32 = "1" + std::string(20000, 'V');
    REQUIRE(to_string(ones, 2) == binary);
    REQUIRE(to_string(ones, 4) == base4);
    REQUIRE(to_string(ones, 8) == octal);
    REQUIRE(to_string(ones, 16) == hex);
    REQUIRE(to_string(ones, 32) == base32);
    REQUIRE(to_string(-ones, 16) == "-" + hex);
    const auto read_ones = [&ones](const std::string &digits, unsigned base)
    {
      BigInt x;
      REQUIRE(read(digits, x, base));
      REQUIRE(x == ones);
    };
    read_ones(binary, 2);
    read_ones(base4, 4);
    read_ones(octal, 8);
    read_ones(hex, 16);
    read_ones(base32, 32);

    // 10^30000 and 10^30000 - 1.
    const BigInt power = pow(BigInt{10}, 30000);
    const std::string power_digits = "1" + std::string(30000, '0');
    const std::string nines(30000, '9');
    REQUIRE(to_string(power) == power_digits);
    REQUIRE(to_string(power - 1) == nines);
    REQUIRE(to_string(1 - power) == "-" + nines);
    BigInt x;
    REQUIRE(read(power_digits, x));
    REQUIRE(x == power);
    BigInt y;
    REQUIRE(read("-" + nines, y));
    REQUIRE(y == 1 - power);

    // A value without structure, against the reference implementations.
    const BigInt z = pow(BigInt{3}, 2000) + pow(BigInt{7}, 500);
    for(unsigned base : {2u, 7u, 10u, 16u, 36u})
    {
      INFO("base " << base);
      const std::string expected = reference_to_string(z, base);
      REQUIRE(to_string(z, base) == expected);
      REQUIRE(reference_from_string(expected, base) == z);
      BigInt w;
      REQUIRE(read(expected, w, base));
      REQUIRE(w == z);
    }
  }
}
