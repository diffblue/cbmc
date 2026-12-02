// Visual C++'s __if_exists and __if_not_exists in a braced initializer list
// (check natively with clang++ -fms-extensions).
int present = 1;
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
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
