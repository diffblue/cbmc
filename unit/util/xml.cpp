/*******************************************************************\

Module: Unit tests for xmlt

Author: Thomas Kiley

\*******************************************************************/

#include <util/xml.h>

#include <testing-utils/use_catch.h>

#include <sstream>

TEST_CASE("xml_equal", "[core][util][xml]")
{
  SECTION("Empty xml")
  {
    xmlt a;
    xmlt b;
    REQUIRE(a == b);
    REQUIRE_FALSE(a != b);
  }
  SECTION("Matching node")
  {
    xmlt a{"a"};
    a.data = "hello";
    a.attributes = {{"a", "b"}, {"b", "c"}};
    xmlt b{"a"};
    b.data = "hello";
    b.attributes = {{"a", "b"}, {"b", "c"}};

    REQUIRE(a == b);
    REQUIRE_FALSE(a != b);
  }
  SECTION("non-matching node")
  {
    xmlt a{"a"};
    a.data = "hello";
    a.attributes = {{"a", "b"}, {"b", "c"}};
    SECTION("Different name")
    {
      xmlt b{"b"};
      b.data = "hello";
      b.attributes = {{"a", "b"}, {"b", "c"}};

      REQUIRE_FALSE(a == b);
      REQUIRE(a != b);
    }
    SECTION("Different data")
    {
      xmlt b{"b"};
      b.data = "world";
      b.attributes = {{"a", "b"}, {"b", "c"}};

      REQUIRE_FALSE(a == b);
      REQUIRE(a != b);
    }
    SECTION("Different attributes")
    {
      xmlt b{"b"};
      b.data = "world";
      b.attributes = {{"a", "b"}, {"b", "d"}};

      REQUIRE_FALSE(a == b);
      REQUIRE(a != b);
    }
  }
  SECTION("Matching children")
  {
    xmlt a{"a"};
    a.elements = {xmlt{"b"}};
    xmlt b{"a"};
    b.elements = {xmlt{"b"}};

    REQUIRE(a == b);
    REQUIRE_FALSE(a != b);
  }
  SECTION("Non-matching children")
  {
    xmlt a{"a"};
    a.elements = {xmlt{"b"}};
    SECTION("Different child")
    {
      xmlt b{"a"};
      a.elements = {xmlt{"c"}};

      REQUIRE_FALSE(a == b);
      REQUIRE(a != b);
    }
    SECTION("Different sub child")
    {
      xmlt b{"a"};
      xmlt sub_child{"b"};
      sub_child.elements = {xmlt{"d"}};
      a.elements = {sub_child};

      REQUIRE_FALSE(a == b);
      REQUIRE(a != b);
    }
  }
}

TEST_CASE("xml_is_printable_xml", "[core][util][xml]")
{
  // ASCII
  REQUIRE(xmlt::is_printable_xml(""));
  REQUIRE(xmlt::is_printable_xml("a\t\n\r~\x7f"));
  REQUIRE_FALSE(xmlt::is_printable_xml(std::string(1, '\0')));
  REQUIRE_FALSE(xmlt::is_printable_xml("a\x01"));
  REQUIRE_FALSE(xmlt::is_printable_xml("\x1f"));

  // well-formed UTF-8 of characters that XML 1.0 permits: U+00E9, U+65E5,
  // U+D7FF, U+E000, U+FFFD, U+10000, U+10FFFF
  REQUIRE(xmlt::is_printable_xml("caf\xc3\xa9"));
  REQUIRE(xmlt::is_printable_xml("\xe6\x97\xa5"));
  REQUIRE(xmlt::is_printable_xml("\xed\x9f\xbf"));
  REQUIRE(xmlt::is_printable_xml("\xee\x80\x80"));
  REQUIRE(xmlt::is_printable_xml("\xef\xbf\xbd"));
  REQUIRE(xmlt::is_printable_xml("\xf0\x90\x80\x80"));
  REQUIRE(xmlt::is_printable_xml("\xf4\x8f\xbf\xbf"));

  // U+FFFE and U+FFFF are not XML 1.0 characters
  REQUIRE_FALSE(xmlt::is_printable_xml("\xef\xbf\xbe"));
  REQUIRE_FALSE(xmlt::is_printable_xml("\xef\xbf\xbf"));

  // bytes that are not well-formed UTF-8: a lone continuation byte, a
  // truncated sequence, an overlong encoding of '/', an encoded surrogate
  // (U+D800), a code point beyond U+10FFFF, and 0xff
  REQUIRE_FALSE(xmlt::is_printable_xml("\xa9"));
  REQUIRE_FALSE(xmlt::is_printable_xml("caf\xc3"));
  REQUIRE_FALSE(xmlt::is_printable_xml("\xc3("));
  REQUIRE_FALSE(xmlt::is_printable_xml("\xc0\xaf"));
  REQUIRE_FALSE(xmlt::is_printable_xml("\xed\xa0\x80"));
  REQUIRE_FALSE(xmlt::is_printable_xml("\xf4\x90\x80\x80"));
  REQUIRE_FALSE(xmlt::is_printable_xml("\xff"));
}

/// \return what xmlt::escape writes for \p s
static std::string escape(const std::string &s)
{
  std::ostringstream out;
  xmlt::escape(s, out);
  return out.str();
}

/// \return what xmlt::escape_attribute writes for \p s
static std::string escape_attribute(const std::string &s)
{
  std::ostringstream out;
  xmlt::escape_attribute(s, out);
  return out.str();
}

TEST_CASE("xml_escape", "[core][util][xml]")
{
  SECTION("Markup and characters written as character references")
  {
    REQUIRE(escape("a<b>&c\t\x7f\n\r") == "a&lt;b&gt;&amp;c&#9;&#127;\n");
    REQUIRE(
      escape_attribute("a<b>&\"c\t\x7f\n\r") ==
      "a&lt;b&gt;&amp;&quot;c&#9;&#127;&#10;&#13;");
  }

  SECTION("Well-formed UTF-8 of characters that XML 1.0 permits")
  {
    // U+00E9, U+0085 (a control character that XML 1.0 permits), U+65E5,
    // U+FFFD, U+10000, and a backslash followed by digits, all as they are
    const std::string s =
      "caf\xc3\xa9 \xc2\x85 \xe6\x97\xa5 \xef\xbf\xbd \xf0\x90\x80\x80 \\001";
    REQUIRE(escape(s) == s);
    REQUIRE(escape_attribute(s) == s);
  }

  SECTION("Control characters that XML 1.0 cannot contain")
  {
    const std::string s{"\0\x01\x08\x0b\x0c\x0e\x1b\x1f", 8};
    const std::string expected = "\\000\\001\\010\\013\\014\\016\\033\\037";
    REQUIRE(escape(s) == expected);
    REQUIRE(escape_attribute(s) == expected);
  }

  SECTION("U+FFFE and U+FFFF")
  {
    const std::string s = "a\xef\xbf\xbe\xef\xbf\xbf";
    const std::string expected = "a\\357\\277\\276\\357\\277\\277";
    REQUIRE(escape(s) == expected);
    REQUIRE(escape_attribute(s) == expected);
  }

  SECTION("Bytes that are not well-formed UTF-8")
  {
    // 0xff, a lone continuation byte, a truncated sequence followed by '(',
    // an overlong encoding of '/' and an encoded surrogate (U+D800) are
    // written byte by byte; the well-formed U+00E9 that follows is not
    const std::string s =
      "\xff"
      "a\xa9\xc3(\xc0\xaf\xed\xa0\x80\xc3\xa9";
    const std::string expected =
      "\\377a\\251\\303(\\300\\257\\355\\240\\200\xc3\xa9";
    REQUIRE(escape(s) == expected);
    REQUIRE(escape_attribute(s) == expected);
  }

  SECTION("Elements and attributes")
  {
    xmlt xml{"e"};
    xml.set_attribute("a", "x\x01y");
    xml.data = "\xff";
    std::ostringstream out;
    out << xml;
    REQUIRE(out.str() == "<e a=\"x\\001y\">\\377</e>\n");
  }

  SECTION("The output is printable XML whatever the bytes")
  {
    for(unsigned first = 0; first < 256; ++first)
    {
      for(unsigned second = 0; second < 256; ++second)
      {
        const std::string s{
          static_cast<char>(first), static_cast<char>(second)};
        if(
          !xmlt::is_printable_xml(escape(s)) ||
          !xmlt::is_printable_xml(escape_attribute(s)))
        {
          FAIL("bytes " << first << " and " << second);
        }
      }
    }
  }
}
