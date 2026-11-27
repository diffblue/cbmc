typedef struct
{
  int count;
  union
  {
    unsigned wch;
    char bytes[4];
  } value;
} state_t;

union both
{
  unsigned u;
  char c[4];
};

template <class S, class U>
struct holder
{
  S state = S();
  U u = U{};
  int n = 0;
  holder()
  {
  }
  explicit holder(int x) : n(x)
  {
  }
};

int main()
{
  holder<state_t, both> h;
  holder<state_t, both> g(3);
  __CPROVER_assert(
    h.state.count == 0 && h.state.value.wch == 0, "value-initialized struct");
  __CPROVER_assert(h.u.u == 0 && g.u.c[3] == 0, "value-initialized union");
  __CPROVER_assert(g.n == 3, "other constructor");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
