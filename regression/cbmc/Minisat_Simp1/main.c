double fabs(double);
int isnan(double);
double __VERIFIER_nondet_double(void);

int main()
{
  double my_d = __VERIFIER_nondet_double(), dabs;

  __CPROVER_assume(!isnan(my_d));

  dabs = (my_d < 0) ? -my_d : my_d;
  assert(fabs(my_d) == dabs);
}
