typedef int v4si __attribute__((vector_size(16)));
typedef float v4sf __attribute__((vector_size(16)));

int main(void)
{
  v4si v = {1, 2, 3, 4};
  v4sf f = {1.0f, 2.0f, 3.0f, 4.0f};
  v4si r = v << f;
  return 0;
}
