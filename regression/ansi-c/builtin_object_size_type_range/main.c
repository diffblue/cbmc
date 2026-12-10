int main(void)
{
  char buf[2];
  // the type is 0, 1, 2 or 3 (GCC manual, "Object Size Checking")
  return (int)__builtin_object_size(buf, 4);
}
