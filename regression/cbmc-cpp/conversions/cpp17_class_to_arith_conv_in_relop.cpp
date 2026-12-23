// [over.match.oper]/11 + [over.built]: when a binary operator has no
// viable non-member or member operator overload, the operator is treated
// as a built-in operator per [over.built]; the operands are then subject
// to standard or user-defined conversion sequences to the built-in
// operator's parameter types.
//
// Concretely, for `T > 0` where `T` is a class with
// `operator long() const` (e.g., `std::fpos<mbstate_t>` whose
// `operator streamoff()` materialises the user-defined conversion
// to `long`), the conversion sequence
//
//   T -> long           (user-defined)
//   long > int          (built-in)
//
// applies; the user-defined conversion to `long` is unambiguous.
//
// The same shape is in CBMC's own source: `if(this->tellp() > 0)` at
// `src/util/message.h:250`, where `tellp()` returns
// `std::fpos<mbstate_t>`, used by every translation unit that includes
// `<message.h>`.

template <typename T>
class fpos
{
private:
  long _M_off;

public:
  fpos() : _M_off(0)
  {
  }
  // User-defined conversion to long (mirrors libstdc++
  // `fpos<mbstate_t>::operator streamoff()`).
  operator long() const
  {
    return _M_off;
  }
};

fpos<int> get_fpos()
{
  return fpos<int>();
}

int main()
{
  // Rvalue path (function-return temporary).
  if(get_fpos() > 0)
    return 1;

  // Lvalue path (named local).  Both comparisons are false; the test
  // descriptor's negative pattern checks that the conversions are
  // accepted.
  fpos<int> p;
  if(p > 0)
    return 2;

  return 0;
}
