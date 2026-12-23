int x, y;
int main(void)
{
  // a compiler may read x before the statement expression runs
  int r = ({
            x = 1;
            0;
          }) +
          x;
  // a loop with break and continue within the statement expression stays
  // within it, and y is not accessed by the other operand
  int s = ({
            int i = 0;
            while(1)
            {
              ++i;
              if(i < 3)
                continue;
              break;
            }
            y = i;
            0;
          }) +
          x;
  return r + s;
}
