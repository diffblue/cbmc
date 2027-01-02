int main(void)
{
  __CPROVER_natural x;
  __CPROVER_assert(x + 3 != 2, "no natural solution");
}
