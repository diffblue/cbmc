// N5008 [class.base.init]/9 + [class.default.ctor]/4: when a base class
// subobject is initialized by the (implicitly defined) default
// constructor of the derived class, the base's own default constructor
// runs, and per [class.base.init]/9.1 a member with a default member
// initializer (NSDMI, [class.mem.general]/14) is initialized from it.
//
// The bases have fully implicit default constructors (no `B() = default;`),
// and the test covers one derivation level with a direct bool member and a
// base whose member of class type has an int NSDMI.
//
// Reduced from std::optional<std::string>: _Optional_payload_base's
// `bool _M_engaged = false;` must apply, otherwise a default-constructed
// optional has nondet has_value().  g++/clang++ verify at runtime.
extern "C" void __CPROVER_assert(bool, const char *);

struct B
{
  bool e = false;
};
struct D : B
{
};

struct PB
{
  int x = 42;
};
struct M
{
  PB p;
};
struct N : M
{
};

int main()
{
  D d;
  __CPROVER_assert(!d.e, "base bool NSDMI applied");
  N n;
  __CPROVER_assert(n.p.x == 42, "nested int NSDMI applied");
  return 0;
}
