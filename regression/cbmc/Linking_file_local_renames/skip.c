// a global that linking finds in the main symbol table when it renames the
// helper of skip2.c, as skip.c is linked first
int helper$link2;

static int helper(void)
{
  return 0;
}

int skip_value(void);

int main()
{
  __CPROVER_assert(helper() == 0, "helper of skip.c");
  __CPROVER_assert(skip_value() == 1, "helper of skip2.c");
  return 0;
}
