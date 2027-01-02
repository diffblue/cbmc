enum flags
{
  FIRST = 1,
  SECOND = 2
};

int main(void)
{
  // a conversion in the program that yields a value that is not an enumerator
  enum flags x = (enum flags)0;
  return 0;
}
