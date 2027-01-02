_Bool is_ok(void);

int main()
{
  _Bool r = is_ok();
  // a scalar return value is converted by its value, not by its bits
  __CPROVER_assert(r == 1, "r == 1");
  return 0;
}
