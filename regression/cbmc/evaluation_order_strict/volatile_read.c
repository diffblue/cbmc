volatile int device;
int poll(void)
{
  return device;
}
int main(void)
{
  // reading a volatile object may change it
  int r = poll() + device;
  return r;
}
