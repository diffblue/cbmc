// Stands in for a library header (its path contains `/include/').
#pragma once
inline int good_fn(int x)
{
  return x + 1;
}
inline int bad_fn(int x)
{
  // ill-formed on purpose ([expr.ref]/4-5: the object expression of `.' must
  // have class type): every compiler rejects this body
  return x.value;
}
