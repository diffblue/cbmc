int g;

void f(int x)
{
  g -= x;
}

int main()
{
  int sum = 0;
  for(int i = 0; i < 4; i++)
    sum += i;
  for(int i = 0; i < 4; i++)
    sum += i;
  int k = 0;
  while(k < 3)
  {
    f(k);
    g += k;
    g ^= sum;
    sum -= g;
    k++;
  }
  return sum;
}
