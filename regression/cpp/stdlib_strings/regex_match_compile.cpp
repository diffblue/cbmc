// Compile-only test: goto-cc converts a program that constructs and matches a
// std::regex with libstdc++'s <regex>.
#include <regex>

int main()
{
  std::regex r("hello");
  return std::regex_match("hello", r) ? 0 : 1;
}
