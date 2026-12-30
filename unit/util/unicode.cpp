/*******************************************************************\

Module: Unicode conversion tests.

Author: Vojtech Forejt, forejtv@diffblue.com

\*******************************************************************/

#include <util/unicode.h>

#include <testing-utils/use_catch.h>

#include <codecvt>
#include <locale>
#include <optional>
#include <stdexcept>
#include <string>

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

TEST_CASE(
  "Java escapes do not depend on the global locale",
  "[core][util][unicode]")
{
  // With a UTF-8 locale, std::isprint holds for the characters from 0xa0 to
  // 0xff. Make such a locale the global one, if the system has one.
  std::optional<std::locale> utf8_locale;
  for(const char *name : {"C.UTF-8", "en_US.UTF-8", ".UTF-8"})
  {
    try
    {
      utf8_locale = std::locale{name};
      break;
    }
    catch(const std::runtime_error &)
    {
    }
  }
  if(!utf8_locale.has_value() || !std::isprint(L'\u00e9', *utf8_locale))
  {
    WARN("no UTF-8 locale that classifies U+00E9 as printable");
    return;
  }

  struct restore_global_localet
  {
    const std::locale previous;
    ~restore_global_localet()
    {
      std::locale::global(previous);
    }
  } restore{std::locale::global(*utf8_locale)};

  REQUIRE(utf16_native_endian_to_java(u'\u00e9') == "\\u00e9");
  REQUIRE(
    utf16_native_endian_to_java_string(L"\u00a0\u00e9\u00ff") ==
    "\\u00a0\\u00e9\\u00ff");
}
