// Visual C++'s __if_exists and __if_not_exists in a braced initializer list
// (check natively with clang++ -fms-extensions).
int present = 1;

struct P
{
  int x, y;
};

struct Q
{
  int a[2] = {__if_exists(present){
    1,
  } 2};
};

int global[3] = {
  1,
  __if_exists(present){
    2,
  } 3};

int main()
{
  int a[3] = {
    1,
    __if_exists(present){
      2,
    } 3};
  __CPROVER_assert(a[1] == 2 && a[2] == 3, "__if_exists element kept");
  int b[3] = {
    1,
    __if_not_exists(absent){
      2,
    } 3};
  __CPROVER_assert(b[1] == 2 && b[2] == 3, "__if_not_exists element kept");

  // the elements of the other one are dropped, and not compiled
  int c[3] = {
    1,
    __if_exists(absent){
      undeclared,
    } __if_not_exists(present){
      undeclared_too,
    } 2};
  __CPROVER_assert(c[1] == 2 && c[2] == 0, "elements dropped");

  // without a trailing comma, a comma follows the elements
  int d[3] = {__if_exists(present){1, 2}, 3};
  __CPROVER_assert(d[0] == 1 && d[1] == 2 && d[2] == 3, "comma after group");

  P p[2] = {__if_exists(present){
    {1, 2},
  } {3, 4}};
  __CPROVER_assert(p[0].y == 2 && p[1].x == 3, "nested lists");

  Q q;
  __CPROVER_assert(
    global[1] == 2 && global[2] == 3 && q.a[0] == 1 && q.a[1] == 2,
    "other initializers");

  __CPROVER_assert(false, "WRONG (must FAIL)");
}
