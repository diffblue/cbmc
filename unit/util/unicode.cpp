/*******************************************************************\

Module: Unicode conversion tests.

Author: Vojtech Forejt, forejtv@diffblue.com

\*******************************************************************/

#include <testing-utils/use_catch.h>

#include <string>
#include <codecvt>
#include <locale>

#include <util/unicode.h>

// This unit test compares our implementation with codecvt implementation,
// checking bit-by-bit equivalence of results.

static bool paranoid_wstr_equals(const std::wstring &a, const std::wstring &b)
{
  if(a.size() != b.size())
    return false;
  const char
    *pa=reinterpret_cast<const char *>(&a[0]),
    *pb=reinterpret_cast<const char *>(&b[0]);
  for(std::size_t i=0; i<a.size() * sizeof(a.front()); ++i)
  {
    if(pa[i] != pb[i])
      return false;
  }
  return true;
}

// helper print function, can be called for debugging problem
#if 0
#include <iostream>

static void wstr_print(const std::wstring &a, const std::wstring &b)
{
  int endi=(a.size()>b.size())?a.size():b.size();
  const unsigned char
    *pa=reinterpret_cast<const unsigned char *>(&a[0]),
    *pb=reinterpret_cast<const unsigned char *>(&b[0]);
  for(std::size_t i=0; i<endi * sizeof(a.front()); ++i)
  {
    std::cout << ((a.size()<endi)?"x":std::to_string(pa[i]))
      << ' '
      << ((b.size()<endi)?"x":std::to_string(pb[i])) << '\n';
  }
  std::cout << '\n';
}
#endif

static bool compare_utf8_to_utf16(const std::string &in)
{
  const std::wstring s1 = utf8_to_utf16_native_endian(in);

  typedef std::codecvt_utf8_utf16<wchar_t> codecvt_utf8_utf16t;
  std::wstring_convert<codecvt_utf8_utf16t> converter;
  std::wstring s2=converter.from_bytes(in);

  return paranoid_wstr_equals(s1, s2);
}

TEST_CASE("unicode0", "[core][util][unicode]")
{
  const std::string s = u8"abc";
  REQUIRE(compare_utf8_to_utf16(s));
}

TEST_CASE("unicode1", "[core][util][unicode]")
{
  const std::string s = u8"\u0070\u00DF\u00E0\u00EF\u00F0\u00F7\u00F8";
  REQUIRE(compare_utf8_to_utf16(s));
}

TEST_CASE("unicode2", "[core][util][unicode]")
{
  const std::string s = u8"$¢€𐍈";
  REQUIRE(compare_utf8_to_utf16(s));
}

TEST_CASE("unicode3", "[core][util][unicode]")
{
  const std::string s = u8"𐐏𤭢";
  REQUIRE(compare_utf8_to_utf16(s));
}

TEST_CASE("unicode4", "[core][util][unicode]")
{
  const std::string s = u8"дȚȨɌṡʒʸͼἨѶݔݺ→⅒⅀▤▞╢◍⛳⻥龍ンㄗㄸ";
  REQUIRE(compare_utf8_to_utf16(s));
}

TEST_CASE("unicode5", "[core][util][unicode]")
{
  // The last two code points of the Basic Multilingual Plane, which take one
  // UTF-16 code unit each, and the first one beyond it, which takes two.
  const std::string s = u8"\uFFFE\uFFFF\U00010000";
  REQUIRE(compare_utf8_to_utf16(s));
  REQUIRE(utf8_to_utf16_native_endian(s).size() == 4);
}

TEST_CASE("utf16_native_endian_to_java_string", "[core][util][unicode]")
{
  const std::wstring in = L"abc \" ' \\ub374 \\";
  REQUIRE(
    utf16_native_endian_to_java_string(in) == "abc \\\" \' \\\\ub374 \\\\");
}

TEST_CASE("decode_utf8", "[core][util][unicode]")
{
  using resultt = std::optional<std::pair<char32_t, std::size_t>>;

  SECTION("Well-formed sequences")
  {
    REQUIRE(decode_utf8("a", 0) == resultt{{U'a', 1}});
    REQUIRE(decode_utf8(std::string(1, '\0'), 0) == resultt{{0, 1}});
    REQUIRE(decode_utf8("\x7f", 0) == resultt{{0x7f, 1}});
    REQUIRE(decode_utf8("\xc2\x80", 0) == resultt{{0x80, 2}});
    REQUIRE(decode_utf8("caf\xc3\xa9", 3) == resultt{{0xe9, 2}});
    REQUIRE(decode_utf8("\xdf\xbf", 0) == resultt{{0x7ff, 2}});
    REQUIRE(decode_utf8("\xe0\xa0\x80", 0) == resultt{{0x800, 3}});
    REQUIRE(decode_utf8("\xe6\x97\xa5!", 0) == resultt{{0x65e5, 3}});
    REQUIRE(decode_utf8("\xed\x9f\xbf", 0) == resultt{{0xd7ff, 3}});
    REQUIRE(decode_utf8("\xee\x80\x80", 0) == resultt{{0xe000, 3}});
    REQUIRE(decode_utf8("\xef\xbf\xbf", 0) == resultt{{0xffff, 3}});
    REQUIRE(decode_utf8("\xf0\x90\x80\x80", 0) == resultt{{0x10000, 4}});
    REQUIRE(decode_utf8("\xf4\x8f\xbf\xbf", 0) == resultt{{0x10ffff, 4}});
  }

  SECTION("Ill-formed sequences")
  {
    // continuation bytes without a lead byte
    REQUIRE_FALSE(decode_utf8("\x80", 0).has_value());
    REQUIRE_FALSE(decode_utf8("\xc3\xa9", 1).has_value());
    // truncated sequences
    REQUIRE_FALSE(decode_utf8("\xc3", 0).has_value());
    REQUIRE_FALSE(decode_utf8("\xe6\x97", 0).has_value());
    REQUIRE_FALSE(decode_utf8("\xf0\x90\x80", 0).has_value());
    // a continuation byte is missing
    REQUIRE_FALSE(decode_utf8("\xc3(", 0).has_value());
    REQUIRE_FALSE(decode_utf8("\xe6\x97(", 0).has_value());
    // overlong encodings of '/', U+07FF and U+FFFF
    REQUIRE_FALSE(decode_utf8("\xc0\xaf", 0).has_value());
    REQUIRE_FALSE(decode_utf8("\xe0\x9f\xbf", 0).has_value());
    REQUIRE_FALSE(decode_utf8("\xf0\x8f\xbf\xbf", 0).has_value());
    // surrogates U+D800 and U+DFFF
    REQUIRE_FALSE(decode_utf8("\xed\xa0\x80", 0).has_value());
    REQUIRE_FALSE(decode_utf8("\xed\xbf\xbf", 0).has_value());
    // beyond U+10FFFF
    REQUIRE_FALSE(decode_utf8("\xf4\x90\x80\x80", 0).has_value());
    REQUIRE_FALSE(decode_utf8("\xf5\x80\x80\x80", 0).has_value());
    REQUIRE_FALSE(decode_utf8("\xff", 0).has_value());
  }
}
