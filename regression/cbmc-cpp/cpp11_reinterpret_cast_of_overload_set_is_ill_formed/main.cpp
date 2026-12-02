// reinterpret_cast cannot select a function from an overload set.
void *mc(void *p)
{
  return p;
}
const void *mc(const void *p)
{
  return p;
}
typedef const void *(*F)(const void *);
int main()
{
  F f = reinterpret_cast<F>(mc);
  return f != 0;
}
