typedef int v4si __attribute__((vector_size(16)));

int main(void)
{
  v4si v = {1, 2, 3, 4};
  v4si r = v >> 1.5;
  return 0;
}
