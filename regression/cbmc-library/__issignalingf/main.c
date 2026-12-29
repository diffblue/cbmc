int __issignalingf(float);

int main()
{
  union
  {
    unsigned int i;
    float f;
  } q = {0x7FC00001u}, s = {0xFF800001u}, inf = {0x7F800000u};
  __CPROVER_assert(!__issignalingf(q.f), "a quiet NaN is not signalling");
  __CPROVER_assert(__issignalingf(s.f), "a signalling NaN is signalling");
  __CPROVER_assert(!__issignalingf(inf.f), "infinity is not signalling");
  __CPROVER_assert(!__issignalingf(1.0f), "1 is not signalling");
  return 0;
}
