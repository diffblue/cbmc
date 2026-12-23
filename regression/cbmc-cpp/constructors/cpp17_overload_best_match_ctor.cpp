// Overload resolution among multiple converting constructors picks the
// best-ranked candidate per [over.match.best]; a second viable
// converting constructor makes the conversion ambiguous only if it ranks
// as well as the best one.
//
// Reduced from dog-fooding goto-cc on
// src/util/fixedbv.cpp:34, which calls
//   power(2, spec.get_fraction_bits())
// where `power` is `mp_integer power(const mp_integer&, const
// mp_integer&)` (mp_integer = BigInt) and BigInt has overloaded
// constructors for int / unsigned / long signed / long unsigned.

class BigInt
{
public:
  BigInt()
  {
  }
  BigInt(int)
  {
  }
  BigInt(unsigned)
  {
  }
  BigInt(long signed int)
  {
  }
  BigInt(long unsigned int)
  {
  }
};

BigInt power(const BigInt &base, const BigInt &exp)
{
  return BigInt{};
}

int main()
{
  unsigned long bits = 10;
  power(2, bits); // int -> BigInt and unsigned long -> BigInt
                  // each has a unique best ctor in the overload set
  return 0;
}
