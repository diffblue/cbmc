// Visual C++'s __if_exists and __if_not_exists statements (check natively with
// clang++ -fms-extensions).
int present = 1;
int main()
{
  int r = 0;
  __if_exists(present)
  {
    r = 1;
  }
  __if_not_exists(absent)
  {
    r += 2;
  }
  __CPROVER_assert(r == 3, "__if_exists statements");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
