// Clang accepts complex bit-precise integer types, GCC 14 rejects them.
_Static_assert(
  sizeof(_Complex _BitInt(8)) == 2 * sizeof(_BitInt(8)),
  "_Complex _BitInt(8)");
_Static_assert(
  sizeof(_Complex unsigned _BitInt(12)) == 2 * sizeof(unsigned _BitInt(12)),
  "_Complex unsigned _BitInt(12)");

int main(void)
{
  return 0;
}
