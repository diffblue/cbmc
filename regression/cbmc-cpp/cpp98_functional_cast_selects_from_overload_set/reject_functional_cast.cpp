// A functional cast to a function pointer type whose target type matches no
// function of the overload set.
typedef unsigned long size_type;
void *mc(void *p, int, size_type)
{
  return p;
}
const void *mc(const void *p, int, size_type)
{
  return p;
}
typedef void const *(*F)(void const *, long, size_type);
int main()
{
  F f = F(mc);
  return f != 0;
}
