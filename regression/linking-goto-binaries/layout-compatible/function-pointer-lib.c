unsigned apply(unsigned (*f)(const unsigned *), const unsigned *p)
{
  return f(p);
}
