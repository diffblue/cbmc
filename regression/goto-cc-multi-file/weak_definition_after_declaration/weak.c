#ifdef __GNUC__
const char banner[] __attribute__((weak)) = "weak";
int counter __attribute__((weak)) = 1;
#endif
