int main()
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_assigns(i)
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      int j = i;
      while(j < 3)
        // clang-format off
        __CPROVER_assigns()
        // clang-format on
        {
          int k = j + 1;
          if(k > j)
            break;
          __CPROVER_assume(0);
        }
    }
  return 0;
}
