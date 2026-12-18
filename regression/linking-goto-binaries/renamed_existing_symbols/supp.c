int counter = 2;

int value(void)
{
  return 20;
}

int supp_counter(void)
{
  return counter;
}

int supp_value(void)
{
  return value();
}
