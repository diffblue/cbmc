/*******************************************************************\

Module: Unit tests of report_preprocessor_diagnostics

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests of report_preprocessor_diagnostics: which source location
/// and text each line of a preprocessor's diagnostics is reported with.

#include <util/message.h>
#include <util/preprocessor_diagnostics.h>
#include <util/source_location.h>

#include <testing-utils/use_catch.h>

#include <sstream>
#include <string>
#include <vector>

namespace
{
/// Keeps the level, text and location of each message.
class capturing_message_handlert : public message_handlert
{
public:
  struct recordt
  {
    unsigned level;
    std::string text;
    source_locationt location;
  };
  std::vector<recordt> messages;

  void print(unsigned level, const std::string &message) override
  {
    messages.push_back({level, message, source_locationt{}});
  }

  void print(
    unsigned level,
    const std::string &message,
    const source_locationt &location) override
  {
    messages.push_back({level, message, location});
  }

  void print(unsigned, const xmlt &) override
  {
  }

  void print(unsigned, const jsont &) override
  {
  }

  void flush(unsigned) override
  {
  }
};
} // namespace

TEST_CASE("Diagnostics of C preprocessors", "[core][util]")
{
  std::istringstream errors{
    "main.c:3:2: error: #error boom\n"
    "file a.c line 2 column 7 function f: bad thing\n"
    "In file included from x.h:1,\n"
    "cc1: some warnings\n"};
  capturing_message_handlert handler;
  messaget log{handler};

  SECTION("as errors")
  {
    report_preprocessor_diagnostics(errors, false, log);
    REQUIRE(handler.messages.size() == 4);

    const auto &gcc = handler.messages[0];
    REQUIRE(gcc.level == messaget::M_ERROR);
    REQUIRE(gcc.text == "main.c:3:2: error: #error boom");
    REQUIRE(gcc.location.get_file() == "main.c");
    REQUIRE(gcc.location.get_line() == "3");
    REQUIRE(gcc.location.get_column().empty());

    const auto &cprover = handler.messages[1];
    REQUIRE(cprover.text == "bad thing");
    REQUIRE(cprover.location.get_file() == "a.c");
    REQUIRE(cprover.location.get_line() == "2");
    REQUIRE(cprover.location.get_column() == "7");
    REQUIRE(cprover.location.get_function() == "f");

    REQUIRE(handler.messages[2].text == "In file included from x.h:1,");
    REQUIRE(handler.messages[2].location.get_file().empty());
    REQUIRE(handler.messages[3].text == "cc1: some warnings");
    REQUIRE(handler.messages[3].location.get_line().empty());
  }

  SECTION("as warnings")
  {
    report_preprocessor_diagnostics(errors, true, log);
    REQUIRE(handler.messages.size() == 4);
    for(const auto &message : handler.messages)
      REQUIRE(message.level == messaget::M_WARNING);
  }
}
