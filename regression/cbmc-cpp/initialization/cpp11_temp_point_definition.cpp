// Per [temp.point] p1: when a function template is instantiated, the
// point of instantiation is located such that the definition (not
// just a forward declaration) is visible, so zero<int>() and
// zero<long>() use the definition below.

// Forward declaration with no body.
template <class T>
T zero();

// Definition appears later in the same TU.
template <class T>
T zero()
{
  return 0;
}

int main()
{
  // A body-less function would return a nondet value, so the assertions
  // below hold only if the instantiations use the definition.
  __CPROVER_assert(zero<int>() == 0, "zero<int> returns 0");
  __CPROVER_assert(zero<long>() == 0L, "zero<long> returns 0");
  return 0;
}
