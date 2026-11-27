// [basic.def.odr]/5, [expr.prim.lambda.capture]/12: a constexpr local whose
// value a lambda uses is not odr-used and is not captured by a
// capture-default; capturing it by reference made symbolic execution stop
// with "address_arithmetic does not handle constant"
extern "C" void __CPROVER_assert(bool, const char *);

struct Cfg
{
  unsigned kind;
  unsigned info;
};

template <bool a>
unsigned f(Cfg cfg)
{
  constexpr bool skip = a;
  constexpr unsigned offset = 3;
  Cfg passthru;
  Cfg &r = [&]() -> Cfg &
  {
    if constexpr(skip)
    {
      passthru = {0u, cfg.info};
      return passthru;
    }
    return cfg;
  }();
  r.kind += offset;
  return [=]() { return r.kind + offset; }();
}

int main()
{
  Cfg c{3u, 7u};
  __CPROVER_assert(f<false>(c) == 9u, "by reference");
  __CPROVER_assert(f<true>(c) == 6u, "constexpr condition");

  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
