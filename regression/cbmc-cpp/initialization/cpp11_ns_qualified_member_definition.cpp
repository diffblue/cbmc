// N5008 [class.mfct]/2 + [namespace.qual]: an out-of-line member
// definition may carry a redundant namespace qualifier even inside
// that namespace (libstdc++ <streambuf>'s defaulted
// basic_streambuf copy constructor).  In A::B<args>::member the leading
// component A may name a namespace as well as a class.  Reduced from the
// preprocessed libstdc++ <regex>.
extern "C" void __CPROVER_assert(bool, const char *);
namespace std
{
template <typename>
struct basic_streambuf
{
  basic_streambuf(const basic_streambuf &);
};
template <typename _Traits>
std::basic_streambuf<_Traits>::basic_streambuf(const basic_streambuf &) =
  default;
} // namespace std
int main()
{
  __CPROVER_assert(true, "converts");
  return 0;
}
