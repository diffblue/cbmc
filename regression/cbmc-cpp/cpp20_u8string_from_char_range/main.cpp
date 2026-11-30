// N5008 [string.cons]/20-21: basic_string(InputIterator first, InputIterator
// last, const Allocator &) takes iterators over any element type that
// converts to char8_t, such as const char *
#include <string>

int main()
{
  const char s[] = "ab";
  std::u8string u(s, s + 2, std::allocator<char8_t>());
  __CPROVER_assert(u.size() == 2, "size");
  __CPROVER_assert(u[0] == u8'a' && u[1] == u8'b', "elements");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
