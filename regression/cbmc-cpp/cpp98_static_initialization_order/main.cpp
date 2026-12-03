// Constant initialization precedes dynamic initialization, which follows the
// order of the definitions.
int f()
{
  return 2;
}
const int k = 3;
int b = k + 1;
extern int later;
int first = later + 1;
int later = f();
int zz = f();
int aa = zz + 1;
int *pz = &zz;
int arr[2] = {zz, k};
struct P
{
  int a, b;
};
P p = {aa, k};
int main()
{
  __CPROVER_assert(b == 4, "constant-initialized from a const variable");
  __CPROVER_assert(first == 1, "reads the zero-initialized later variable");
  __CPROVER_assert(later == 2 && aa == 3, "in the order of definition");
  __CPROVER_assert(pz == &zz, "an address constant");
  __CPROVER_assert(arr[0] == 2 && arr[1] == 3, "an array");
  __CPROVER_assert(p.a == 3 && p.b == 3, "an aggregate");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
