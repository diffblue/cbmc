// Implicit conversion `char[N]` -> `std::string` on a constructor default
// argument, when <sstream> (or any header that transitively triggers full
// elaboration of std::basic_string) is in the translation unit.
//
// Reduced from compiling CBMC's own src/util/exception_utils.h:62 with
// goto-cc:
//   invalid_command_line_argument_exceptiont(
//     std::string reason,
//     std::string option,
//     std::string correct_input = "");
//
// The libstdc++ basic_string constructor that converts the string literal,
//   template<typename = _RequireAllocator<_Alloc>>
//   basic_string(const _CharT* __s, const _Alloc& __a = _Alloc());
// is a member *template* with a SFINAE guard.  It is a converting
// constructor like any other, so `char[1]` -> `std::string` is a valid
// implicit conversion.

#include <sstream>
#include <string>

class ex
{
public:
  ex(std::string reason = "");
};

ex::ex(std::string reason)
{
  (void)reason;
}

int main()
{
  ex e;
  return 0;
}
