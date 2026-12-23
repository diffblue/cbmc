// N5008 [lex.icon]: digit separators (') in an integer literal are ignored
// when determining its value
int main()
{
  int y = 1'000'000;
  __CPROVER_assert(y == 1000000, "digit separator");
  __CPROVER_assert(y != 1000000, "WRONG (must FAIL)");
  return 0;
}
