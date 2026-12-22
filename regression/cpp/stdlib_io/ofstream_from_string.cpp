// Compile-only test: goto-cc converts a program that constructs a
// std::ofstream from a std::string with libstdc++'s <fstream> (basic_filebuf,
// the destructor chain of basic_ofstream, locale and ios_base).
#include <fstream>
#include <string>

int main()
{
  std::string name = "out.txt";
  auto out = std::ofstream{name};
  return 0;
}
