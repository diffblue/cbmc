// A _Static_assert of arithmetic on complex numbers: make_constant binds its
// rounding mode, as C evaluates it during translation
_Static_assert(__real__((1.0 + 2.0i) * 2.0) == 2.0, "");

int main()
{
  return 0;
}
