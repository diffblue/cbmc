template <class T>
struct hasher
{
};

template <class T, class H = hasher<T>>
struct table
{
  H h;
  int hash(const T &t) const
  {
    return h(t);
  }
};

template <class T>
struct vec
{
  T *p = nullptr;
};

struct key
{
  int k;
};

struct holder
{
  // names table<key> (and so hasher<key>) without requiring it to be
  // complete ([temp.inst]/2)
  vec<table<key>> tables;
};

// the explicit specialization follows the naming, but precedes every use
// that requires the specialization to be complete ([temp.expl.spec]/7)
template <>
struct hasher<key>
{
  int operator()(const key &k) const
  {
    return k.k + 1;
  }
};

int main()
{
  table<key> t;
  __CPROVER_assert(t.hash(key{2}) == 3, "the explicit specialization");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
