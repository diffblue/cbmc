// N5008 [temp.constr.order] + [over.match.best.general]/2.5: when two
// function-template overloads are otherwise indistinguishable, the
// more-constrained one is chosen.  Cheap subsumes Cheap||Rare (a constraint
// subsumes a disjunction containing it), so f<Cheap> is more constrained than
// f<CheapOrRare> and must be selected for an int argument, returning 1
// (matching g++).
//
// The two overloads have the same signature, so only their associated
// constraints, compared by their normal forms ([temp.constr.order]/1), tell
// them apart.
template <typename T>
concept Cheap = sizeof(T) >= 1;
template <typename T>
concept Rare = sizeof(T) >= 1000;
template <typename T>
concept CheapOrRare = Cheap<T> || Rare<T>;

template <Cheap T>
int f(T)
{
  return 1; // more constrained: Cheap subsumes Cheap||Rare
}
template <CheapOrRare T>
int f(T)
{
  return 2; // less constrained
}

int main()
{
  int r = f(0);
  __CPROVER_assert(r == 1, "more-constrained overload must win");
  __CPROVER_assert(r == 99, "WRONG (must FAIL)");
}
