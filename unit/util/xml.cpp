/*******************************************************************\

Module: Unit tests for xmlt

Author: Thomas Kiley

\*******************************************************************/

#include <testing-utils/use_catch.h>
#include <util/xml.h>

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
