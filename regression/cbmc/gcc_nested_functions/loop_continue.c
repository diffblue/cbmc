int main(void)
{
  for(int i = 0; i < 2; ++i)
  {
    // the loop does not extend into the nested function
    void b(void)
    {
      continue;
    }

    b();
  }

  return 0;
}
