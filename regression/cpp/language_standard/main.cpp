// goto-cc parses with the C++ standard that the native compiler preprocesses
// with: that of the last -std for C++ or -ansi, or else the native default.
// Some descs define PREVIOUS and LATEST, the values of __cplusplus for the
// previous standard and for the selected one; provisional names (c++2a,
// c++2b) may report values in between.

#ifdef PREVIOUS
static_assert(
  __cplusplus > PREVIOUS && __cplusplus <= LATEST,
  "__cplusplus is that of the selected standard");
#endif

int main()
{
  // a keyword since C++11
  int *p = nullptr;
  return p == 0 ? 0 : 1;
}
