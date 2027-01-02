int f(int m)
{
  // C11 6.7.6.2p2: variable length array with static storage duration
  static int(*q)[m], E[m];
  return q == &E;
}

int main(void)
{
  return f(1);
}
