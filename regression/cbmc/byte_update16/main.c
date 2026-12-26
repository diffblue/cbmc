int main()
{
  unsigned len = __VERIFIER_nondet_unsigned();
  unsigned A[len];
  if(len > 1 || len == 0 || sizeof(unsigned) != 4)
    return 0;

  A[0] = 0xA5FFFFA5U;
  __CPROVER_bitvector[1] *bptr = &A[len - 1];
  *bptr = 0;
  // The single bit at the lowest address of A[0] is the least significant bit
  // of its first byte on little-endian targets, and the most significant one
  // on big-endian targets.
#ifdef BIG_ENDIAN_TARGET
  __CPROVER_assert(A[0] == 0x25FFFFA5U, "MSB of the first byte cleared");
#else
  __CPROVER_assert(A[0] == 0xA5FFFFA4U, "LSB of the first byte cleared");
#endif
}
