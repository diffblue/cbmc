int main(void)
{
  // before C23, auto is a storage-class specifier, and the type is int
  auto d = 1.5;
  _Static_assert(
    __builtin_types_compatible_p(__typeof__(d), int), "implicit int");
  return d;
}
