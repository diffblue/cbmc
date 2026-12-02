// A struct with an anonymous struct member returned by value from a C function
// (c.c).
struct T
{
  int a;
  struct
  {
    int b;
    int c;
  };
};

extern "C" struct T make(int v);
extern "C" int sum(struct T t);

int main()
{
  T m = make(7);
  __CPROVER_assert(m.a == 6, "returned a");
  __CPROVER_assert(m.b == 7, "returned b");
  __CPROVER_assert(m.c == 8, "returned c");
  T t;
  t.a = 1;
  t.b = 2;
  t.c = 3;
  __CPROVER_assert(sum(t) == 123, "passed by value");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
