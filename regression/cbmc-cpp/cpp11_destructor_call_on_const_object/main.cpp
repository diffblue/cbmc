#include <new>

int destroyed = 0;

struct obj
{
  int v;
  ~obj()
  {
    ++destroyed;
  }
};

// as libstdc++'s std::_Destroy, with T a const class for
// std::make_shared<const T>
template <typename T>
void destroy(T *p)
{
  p->~T();
}

int main()
{
  alignas(obj) unsigned char buf[sizeof(obj)];
  const obj *p = new(buf) obj{3};
  destroy(p);
  const volatile obj *q = new(buf) obj{4};
  q->~obj();
  __CPROVER_assert(destroyed == 2, "destroyed");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
