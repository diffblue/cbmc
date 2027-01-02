void for_loops(void)
{
#pragma CPROVER unwind 3
  for(int i = 0; i < 5; ++i)
  {
    for(int j = 0; j < 2; ++j)
      ;
  }
}

void for_in_bounds(void)
{
#pragma CPROVER unwind 6
  for(int i = 0; i < 5; ++i)
    ;
}

void while_exceeded(void)
{
  int k = 0;
#pragma CPROVER unwind 2
  while(k < 5)
    ++k;
}

void while_in_bounds(void)
{
  int k = 0;
#pragma CPROVER unwind 5
  while(k < 4)
    ++k;
}

void do_while_exceeded(void)
{
  int k = 0;
#pragma CPROVER unwind 2
  do
    ++k;
  while(k < 4);
}

void do_while_in_bounds(void)
{
  int k = 0;
#pragma CPROVER unwind 4
  do
    ++k;
  while(k < 4);
}

int main(void)
{
  int choice;
  switch(choice)
  {
  case 0:
    for_loops();
    break;
  case 1:
    for_in_bounds();
    break;
  case 2:
    while_exceeded();
    break;
  case 3:
    while_in_bounds();
    break;
  case 4:
    do_while_exceeded();
    break;
  default:
    do_while_in_bounds();
  }
}
