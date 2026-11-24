int called;

struct large
{
  long value[3];
};

struct large make_large(int n)
{
  called = n;
  struct large l = {{1, 2, 3}};
  return l;
}
