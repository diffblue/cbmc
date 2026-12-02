// An unknown name after an assignment of a std::string: the error is the only
// message.
#include <string>
void f(char *buf)
{
  std::string s;
  s = buf;
  undefined_function(buf);
}
