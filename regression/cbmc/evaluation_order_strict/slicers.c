int x;

int set(void)
{
  x = 1;
  return 0;
}

int get(void)
{
  return x;
}

int main(void)
{
  return set() + get();
}
