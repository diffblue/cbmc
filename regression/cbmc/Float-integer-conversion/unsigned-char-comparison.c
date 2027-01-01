int main()
{
  float f = __VERIFIER_nondet_float();
  double d;
  unsigned char x = __VERIFIER_nondet_char();

  d = f;

  if(f == x)
    assert(d == x);
}
