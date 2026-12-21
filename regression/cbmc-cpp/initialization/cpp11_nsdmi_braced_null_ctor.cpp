// A default member initializer (NSDMI) `shared_ptrt nothing{0}` where
// the class has constructors from shared_ptrt&& and from
// std::nullptr_t: list-initialization considers both, and the
// nullptr_t one wins -- 0 is a null pointer constant
// ([conv.ptr]/1) and binding shared_ptrt&& to 0 would need a
// user-defined conversion, which [over.ics.rank]/2.1 ranks below a
// standard conversion.  g++ and clang++ pick the nullptr_t constructor.
// The same initializer is valid for a local variable too; this test
// covers the NSDMI form ([class.mem.general]/14).  Distilled from
// std::shared_ptr use in analyses/variable-sensitivity/
// abstract_value_object.h (value_range_implementationt).
extern "C" void __CPROVER_assert(bool, const char *);

struct shared_ptrt
{
  int tag;
  shared_ptrt(shared_ptrt &&r) : tag(2)
  {
  }
  shared_ptrt(decltype(nullptr)) : tag(1)
  {
  }
};

struct value_ranget
{
  shared_ptrt nothing{0};
};

int main()
{
  value_ranget v;
  __CPROVER_assert(v.nothing.tag == 1, "NSDMI picks the nullptr_t ctor");
  return 0;
}
