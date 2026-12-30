double __VERIFIER_nondet_double(void);

int main()
{
  double a = __VERIFIER_nondet_double(), b = __VERIFIER_nondet_double();

  union {
    double f;
    long long unsigned int i; // needs to have 64 bits
  } au = {0}, bu = {0};

  au.f = a;
  bu.f = b;

  assert((au.i == bu.i) == __CPROVER_equal(a, b));
}
