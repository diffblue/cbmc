struct impl
{
  struct impl *next;
};

int list_size(struct impl *l)
{
  return l->next != 0;
}
