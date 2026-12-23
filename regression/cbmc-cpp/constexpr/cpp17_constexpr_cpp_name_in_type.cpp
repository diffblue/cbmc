// A constexpr static member function whose body names a member typedef
// as the target type of a cast (`static_cast<int_type>(-1)`) is called
// through a template parameter (`Tr::eof()`) from a static member of a
// class template.  `int_type` in the callee's body is looked up in the
// callee's class scope (synth::char_traits<char>, where it is `int`),
// also when the constant call is evaluated in the caller.
//
// This is the shape of libstdc++ 13's char_traits<char>::eof(), which
// every translation unit including <sstream> uses:
//
//   /usr/include/c++/13/bits/char_traits.h line 467 function eof:
//   { return static_cast<int_type>(_GLIBCXX_STDIO_EOF); }
//
// Reduced form:
//   namespace synth {
//     template<typename T> struct char_traits { /* no int_type */ };
//     template<> struct char_traits<char> {
//       typedef int int_type;
//       static constexpr int_type eof() noexcept
//       { return static_cast<int_type>(-1); }   // <-- cast to a typedef
//     };
//   }
//   template<typename T, typename Tr = synth::char_traits<T>>
//   struct sbuf {
//     typedef typename Tr::int_type int_type;
//     static int_type get_eof() { return Tr::eof(); }
//   };
//   sbuf<char>::get_eof();   // calls the constexpr eof

namespace synth
{
template <typename _CharT>
struct char_traits
{
  typedef _CharT char_type;
};

template <>
struct char_traits<char>
{
  typedef char char_type;
  typedef int int_type;
  // The body names the member typedef `int_type` as the target type of
  // `static_cast`.
  static constexpr int_type eof() noexcept
  {
    return static_cast<int_type>(-1);
  }
};
} // namespace synth

template <typename T, typename Tr = synth::char_traits<T>>
struct sbuf
{
  typedef typename Tr::int_type int_type;
  // Calls the constexpr Tr::eof(); the `int_type` in its body belongs to
  // Tr's scope.
  static int_type get_eof()
  {
    return Tr::eof();
  }
};

int main()
{
  auto x = sbuf<char>::get_eof();
  (void)x;
  return 0;
}
