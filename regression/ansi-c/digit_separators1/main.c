// C23 6.4.4.1 and 6.4.4.2: a digit separator ' may appear between any two
// digits of an integer or floating constant
_Static_assert(1'000'000 == 1000000, "decimal");
_Static_assert(0xDEAD'BEEF == 3'735'928'559, "hexadecimal");
_Static_assert(0b1'0 == 2, "binary");
_Static_assert(0B1010'1010 == 0xaa, "binary, upper-case prefix");
_Static_assert(0'17 == 15, "octal");
_Static_assert(0'0 == 0, "octal zero");
_Static_assert(1'000u == 1000u, "suffix");
_Static_assert(1'0'0ULL == 100ULL, "long long suffix");

// the type depends on the value, not on the spelling
_Static_assert(
  sizeof(2'147'483'647) == sizeof(int) &&
    sizeof(0xFFFF'FFFF'FFFF'FFFF) == sizeof(unsigned long long),
  "type");

_Static_assert(0.500'000'000 == 0.5, "fraction");
_Static_assert(1'0.2'5 == 10.25, "whole number and fraction");
_Static_assert(.2'5 == 0.25, "no whole number");
_Static_assert(1'0e1'0 == 1e11, "exponent");
_Static_assert(1'5e-0'1 == 1.5, "negative exponent");
_Static_assert(1'0. == 10.0, "no fraction");
_Static_assert(0x1'0p1'0 == 16384.0, "hexadecimal floating constant");
_Static_assert(0x1.8'0p1 == 3.0, "hexadecimal fraction");
_Static_assert(sizeof(1'0.0f) == sizeof(float), "floating suffix");

// character constants are not digit separators
_Static_assert('1' + 1'0 == '1' + 10, "character constant");
int a[] = {1, '2', 3'4, '5'};
_Static_assert(sizeof(a) == 4 * sizeof(int), "four elements");

// as used by Autoconf 2.73's C23 test program
_Static_assert(0xDEAD'BEEF == 3'735'928'559);
_Static_assert(0.500'000'000 == 0.5);

int main(void)
{
  return a[2] != 34;
}
