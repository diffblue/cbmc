int main(void)
{
  int a;

  switch(a)
  {
  case 1:
  {
    // the switch does not extend into the nested function
    int b(void)
    {
    case 2:
      return 1;
    }

    return b();
  }
  }

  return 0;
}
