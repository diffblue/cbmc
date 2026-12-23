struct block
{
  char data[32];
};
struct pair
{
  struct block first, second;
} p;
struct block b;
int set_first(void)
{
  // writes bytes 0 to 31 of p
  p.first = b;
  return 0;
}
int get_second(void)
{
  // reads byte 32 of p
  return p.second.data[0];
}
int get_last_of_first(void)
{
  // reads byte 31 of p
  return p.first.data[31];
}
int main(void)
{
  int r = set_first() + get_second();
  int s = set_first() + get_last_of_first();
  return r + s;
}
