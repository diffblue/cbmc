int main()
{
  __CPROVER_assert(sizeof(void *) == 4, "s390 has 32-bit pointers");
}
