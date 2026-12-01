// A friend of a derived class may name a protected member of a public base,
// and a private-base member, in a class member access on a derived object.
class B
{
protected:
  static int sf(int x)
  {
    return x + 1;
  }
  int mf(int x)
  {
    return x + 2;
  }
};

class D : public B
{
  friend int static_through_object();
  friend int non_static_through_object();
};
int static_through_object()
{
  D d;
  return d.sf(1);
}
int non_static_through_object()
{
  D d;
  return d.mf(1);
}

class P : private B
{
  friend int through_private_base();
};
int through_private_base()
{
  P p;
  return p.sf(2);
}

#ifdef NOT_A_FRIEND
int not_a_friend()
{
  D d;
  return d.sf(1);
}
#endif

int main()
{
  __CPROVER_assert(static_through_object() == 2, "static member");
  __CPROVER_assert(non_static_through_object() == 3, "non-static member");
  __CPROVER_assert(through_private_base() == 3, "private base");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
