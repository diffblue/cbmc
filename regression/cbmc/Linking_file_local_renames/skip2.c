// a global in the symbol table being linked, which is not in the main symbol
// table yet when linking renames the helper of this file
int helper$link1;

static int helper(void)
{
  return 1;
}

int skip_value(void)
{
  return helper();
}
