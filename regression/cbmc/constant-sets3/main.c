int nondet_int(void);

int main(void)
{
  // tag is 1 or 2 after the merge of the branches
  int tag;
  if(nondet_int())
    tag = 1;
  else
    tag = 2;

  // where tag is not 1, it is 2
  if(tag != 1)
  {
    int copy = tag;
    __CPROVER_assert(copy == 2, "tag is 2 where it is not 1");
  }

  // a condition that excludes every constant but one
  if(tag < 2)
    __CPROVER_assert(tag == 1, "tag is 1 where it is less than 2");
  return 0;
}
