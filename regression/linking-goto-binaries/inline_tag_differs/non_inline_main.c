struct impl
{
  int count;
};

int list_size(struct impl *l)
{
  return l->count;
}

int main(void)
{
  struct impl l = {1};
  return list_size(&l);
}
