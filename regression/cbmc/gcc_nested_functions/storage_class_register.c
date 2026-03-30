int main(void)
{
  // GCC rejects storage classes other than auto on nested functions
  register int g(void)
  {
    return 7;
  }

  return g() == 7 ? 0 : 1;
}
