// texinfo's info/infokey.c declares a function with return type int that
// info/infomap.c defines with return type void.
void use_int(void)
{
  int bump(int);
  bump(1);
}
