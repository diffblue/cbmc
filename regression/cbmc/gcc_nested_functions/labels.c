// Labels and gotos of the enclosing function on both sides of a nested
// function definition: type checking the nested function must neither discard
// the labels defined before it nor the uses of labels defined after it.
int main(void)
{
  int x = 0;

  goto forward;

back:
  x += 10;
  goto done;

  int inc(int y)
  {
    return y + 1;
  }

forward:
  x = inc(x);
  goto back;

done:
  __CPROVER_assert(x == 11, "gotos across a nested function definition");

  return 0;
}
