// globals with numbers that leave gaps, which linking finds when it renames
// the helper of gaps2.c, as gaps.c is linked first
int helper$link1, helper$link2, helper$link4, helper$link5, helper$link6;

static int helper(void)
{
  return 0;
}

int gaps_value(void);

int main()
{
  __CPROVER_assert(helper() == 0, "helper of gaps.c");
  __CPROVER_assert(gaps_value() == 1, "helper of gaps2.c");
  return 0;
}
