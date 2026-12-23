// A nested function defined in a loop body uses the variable of the current
// iteration.
int (*pointers[3])(void);

int main(void)
{
  for(int i = 0; i < 3; ++i)
  {
    int v = i * 10;

    int get(void)
    {
      return v;
    }

    pointers[i] = get;
    __CPROVER_assert(pointers[i]() == i * 10, "current iteration");
  }

  return 0;
}
