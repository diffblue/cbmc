// Copy and move constructors and assignment operators must take their
// argument by reference.
struct dstringt
{
  dstringt(const dstringt &other);
  dstringt &operator=(const dstringt &other);
  void set(const dstringt &other);
};
