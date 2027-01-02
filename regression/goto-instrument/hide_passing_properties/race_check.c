int x;

void *thread(void *arg)
{
  x = 1;
  return 0;
}

int main(void)
{
__CPROVER_ASYNC_1:
  thread(0);
  return 0;
}
