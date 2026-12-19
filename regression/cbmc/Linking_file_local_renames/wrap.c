// helper$link0 and helper$link<2^i> for i from 0 to 63, which linking
// finds when it renames the helper of wrap2.c, as wrap.c is linked first
int helper$link0;
int helper$link1;
int helper$link2;
int helper$link4;
int helper$link8;
int helper$link16;
int helper$link32;
int helper$link64;
int helper$link128;
int helper$link256;
int helper$link512;
int helper$link1024;
int helper$link2048;
int helper$link4096;
int helper$link8192;
int helper$link16384;
int helper$link32768;
int helper$link65536;
int helper$link131072;
int helper$link262144;
int helper$link524288;
int helper$link1048576;
int helper$link2097152;
int helper$link4194304;
int helper$link8388608;
int helper$link16777216;
int helper$link33554432;
int helper$link67108864;
int helper$link134217728;
int helper$link268435456;
int helper$link536870912;
int helper$link1073741824;
int helper$link2147483648;
int helper$link4294967296;
int helper$link8589934592;
int helper$link17179869184;
int helper$link34359738368;
int helper$link68719476736;
int helper$link137438953472;
int helper$link274877906944;
int helper$link549755813888;
int helper$link1099511627776;
int helper$link2199023255552;
int helper$link4398046511104;
int helper$link8796093022208;
int helper$link17592186044416;
int helper$link35184372088832;
int helper$link70368744177664;
int helper$link140737488355328;
int helper$link281474976710656;
int helper$link562949953421312;
int helper$link1125899906842624;
int helper$link2251799813685248;
int helper$link4503599627370496;
int helper$link9007199254740992;
int helper$link18014398509481984;
int helper$link36028797018963968;
int helper$link72057594037927936;
int helper$link144115188075855872;
int helper$link288230376151711744;
int helper$link576460752303423488;
int helper$link1152921504606846976;
int helper$link2305843009213693952;
int helper$link4611686018427387904;
int helper$link9223372036854775808;

static int helper(void)
{
  return 0;
}

int wrap_value(void);

int main()
{
  __CPROVER_assert(helper() == 0, "helper of wrap.c");
  __CPROVER_assert(wrap_value() == 1, "helper of wrap2.c");
  return 0;
}
