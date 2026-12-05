typedef int v4si __attribute__((vector_size(16)));
typedef short v8hi __attribute__((vector_size(16)));

int main(void)
{
  v4si v = {1, 2, 3, 4};
  v8hi h = {1, 2, 3, 4, 5, 6, 7, 8};
  v4si r = v << h;
  return 0;
}
