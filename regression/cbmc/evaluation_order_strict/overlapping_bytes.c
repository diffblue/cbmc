#include <stdint.h>
uint32_t word;
union
{
  uint32_t i;
  uint8_t c;
} u;
int set_byte(void)
{
  // writes byte 1 of word
  ((uint8_t *)&word)[1] = 1;
  return 0;
}
int get_word(void)
{
  return (int)word;
}
int set_c(void)
{
  u.c = 1;
  return 0;
}
int get_i(void)
{
  return (int)u.i;
}
int main(void)
{
  int r = set_byte() + get_word();
  int s = set_c() + get_i();
  return r + s;
}
