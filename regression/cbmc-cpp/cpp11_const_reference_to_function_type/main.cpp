struct ios
{
  int flags = 0;
};
ios &fixed(ios &s)
{
  s.flags |= 4;
  return s;
}
struct out : ios
{
  out &operator<<(bool)
  {
    flags |= 1;
    return *this;
  }
  out &operator<<(ios &(*pf)(ios &))
  {
    pf(*this);
    return *this;
  }
};
template <class T>
void put(out &o, const T &x)
{
  o << x;
}
int main()
{
  out o;
  put(o, fixed);
  __CPROVER_assert(o.flags == 4, "function reference argument");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
