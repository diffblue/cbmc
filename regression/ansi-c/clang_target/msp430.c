// goto-cc with clang's -target msp430 selects the msp430 architecture,
// whose layout in the Clang flavour agrees with clang's
_Static_assert(sizeof(int) == 2, "16-bit int");
_Static_assert(sizeof(void *) == 2, "16-bit pointers");
_Static_assert(sizeof(double) == 8, "64-bit double");
_Static_assert(sizeof(int) == __SIZEOF_INT__, "int as in clang");
_Static_assert(sizeof(void *) == __SIZEOF_POINTER__, "pointers as in clang");
// plain char is unsigned, as in the EABI; clang before version 21 makes it
// signed, unless passed -funsigned-char
#if __clang_major__ >= 21
_Static_assert((char)-1 > 0, "char as in clang");
#endif

int main()
{
}
