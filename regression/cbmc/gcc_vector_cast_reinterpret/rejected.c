#ifdef __GNUC__
typedef unsigned char v4qu __attribute__((vector_size(4)));
typedef unsigned char v8qu __attribute__((vector_size(8)));
typedef int v4si __attribute__((vector_size(16)));
#endif

int main()
{
#ifdef __GNUC__
  v4qu v = {1, 2, 3, 4};
#  ifdef TO_FLOAT
  float f = (float)v;
#  endif
#  ifdef TO_POINTER
  void *p = (void *)v;
#  endif
#  ifdef TO_SHORTER_INTEGER
  unsigned short s = (unsigned short)v;
#  endif
#  ifdef TO_LONGER_VECTOR
  v8qu w = (v8qu)v;
#  endif
#  ifdef TO_VECTOR_OF_LONGER_ELEMENTS
  v4si w = (v4si)v;
#  endif
#  ifdef FROM_SHORTER_INTEGER
  v4si w = (v4si)1;
#  endif
#  ifdef FROM_FLOAT
  v4qu w = (v4qu)1.0f;
#  endif
#endif
  return 0;
}
