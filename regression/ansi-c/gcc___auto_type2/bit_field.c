int main(void)
{
  struct
  {
    unsigned b : 3;
  } x;
  __auto_type b = x.b;
  return 0;
}
