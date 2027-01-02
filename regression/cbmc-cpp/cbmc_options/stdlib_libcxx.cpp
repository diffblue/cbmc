// --stdlib libc++ preprocesses with clang and -stdlib=libc++: the C++
// headers are those of libc++, which defines _LIBCPP_VERSION.
#include <cstddef>

#ifdef _LIBCPP_VERSION
int libcxx_selected;
#endif

int main()
{
  return 0;
}
