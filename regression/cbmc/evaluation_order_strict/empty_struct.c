struct empty
{
};

struct holder
{
  struct empty e;
  int x;
} h;

struct empty z;

int write_empty(void)
{
  // the member e has no bytes
  h.e = z;
  return 0;
}

int read_x(void)
{
  return h.x;
}

int main(void)
{
  return write_empty() + read_x();
}
