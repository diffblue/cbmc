# 1 "back\\slash/a.c"
int main(void)
{
  __CPROVER_assert(0, "after a backslash");
# 10 "b.h" 1 3 4
  __CPROVER_assert(0, "after flags");
#line 20 "c.c"
  __CPROVER_assert(0, "after #line");
#line 30
  __CPROVER_assert(0, "after #line without a file name");
}
