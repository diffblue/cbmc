typedef struct
{
  __CPROVER_bool b[16];
} S;

union U
{
  unsigned short s;
  S bits;
};

int main()
{
  // from bytes to an array of bits
  union U u;
  u.s = 0x0100;
  S t = u.bits;
  __CPROVER_assert(t.b[7], "bit 8 of the value is set");
  __CPROVER_assert(!t.b[15], "bit 0 of the value is clear");

  // from an array of bits to bytes
  S w;
  w.b[0] = 1;
  w.b[1] = 0;
  w.b[2] = 0;
  w.b[3] = 0;
  w.b[4] = 0;
  w.b[5] = 0;
  w.b[6] = 0;
  w.b[7] = 0;
  w.b[8] = 0;
  w.b[9] = 1;
  w.b[10] = 0;
  w.b[11] = 0;
  w.b[12] = 0;
  w.b[13] = 0;
  w.b[14] = 0;
  w.b[15] = 0;
  union U v;
  v.bits = w;
  __CPROVER_assert(v.s == 0x8040, "elements 0 and 9");
  return 0;
}
