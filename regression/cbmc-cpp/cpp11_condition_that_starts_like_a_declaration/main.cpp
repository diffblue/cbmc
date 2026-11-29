struct box
{
  long v;
  explicit operator bool() const
  {
    return v != 0;
  }
  bool operator>=(const box &o) const
  {
    return v >= o.v;
  }
};

int main()
{
  bool m = true;
  box x{1};
  box *p = &x;
  int k = 0;
  // `m && box{2}' would declare a reference box if m were a type
  if(m && box{2} >= x)
    k = 1;
  while(m && box{2} >= *p)
    m = false;
  __CPROVER_assert(k == 1 && !m, "expression conditions");

  // declarations as conditions
  if(box b{3})
    k += b.v;
  switch(int s = k)
  {
  case 4:
    k = 5;
    break;
  }
  __CPROVER_assert(k == 5, "declaration conditions");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
