// -U removes a macro given with -D before it, and one that CBMC
// predefines
#ifdef FOO
#  error "FOO is defined"
#endif
#ifdef __CPROVER__
#  error "__CPROVER__ is defined"
#endif

int main()
{
}
