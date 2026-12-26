// Assigning a bit-precise integer to a bit-field converts its value, not its
// padding bits, which are nondeterministic here.

unsigned _BitInt(37) nondet_u37(void);
_BitInt(37) nondet_s37(void);

struct S
{
  unsigned long long bf : 50;
  long long sbf : 50;
  unsigned _BitInt(37) ubf : 30;
};

int main(void)
{
  unsigned _BitInt(37) n = nondet_u37();
  unsigned long long m = n;
  _BitInt(37) s = nondet_s37();
  long long l = s;

  struct S st = {0, 0, 0};
  st.bf = n;
  __CPROVER_assert(st.bf == m, "unsigned bit-field");
  st.bf = 1;
  st.bf += n;
  __CPROVER_assert(st.bf == m + 1, "compound assignment");
  st.sbf = s;
  __CPROVER_assert(st.sbf == l, "signed bit-field");
  st.bf = s;
  __CPROVER_assert(
    st.bf == ((unsigned long long)l & ((1ULL << 50) - 1)),
    "signed to unsigned");
  st.ubf = s;
  __CPROVER_assert(
    st.ubf == ((unsigned long long)l & ((1ULL << 30) - 1)),
    "bit-precise bit-field");
  return 0;
}
