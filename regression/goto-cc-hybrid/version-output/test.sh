# In hybrid mode, goto-gcc, goto-ld and goto-as print exactly what the native
# tools print for --version and --help, and add nothing of their own to what
# the native tools print for -v, as configure scripts parse this output.

compare()
{
  tool=$1
  shift
  "$tool" "$@" > native.out 2>&1 < /dev/null
  "goto-$tool" "$@" > goto.out 2>&1 < /dev/null
  if cmp -s native.out goto.out; then
    echo "same: $tool $*"
  else
    echo "differs: $tool $*"
    diff native.out goto.out | head -n 5
  fi
}

compare gcc --version
compare gcc --help
compare gcc --target-help
compare gcc -v
compare ld --version
compare ld --help
compare ld --target-help
compare ld --print-sysroot
compare ld -v
compare as --version
compare as -version
compare as --help
compare as --target-help

# With input files, -v prints the version and continues; ld and as print
# nothing else.
goto-gcc -c ../main.c -o main.o
goto-gcc -S ../main.c -o main.s
compare ld -v -r -o main-r.o main.o
goto-instrument --list-goto-functions main-r.o | sed -n 's/^main /ld -v: main /p'
compare as -v -o main-as.o main.s
goto-instrument --list-goto-functions main-as.o | sed -n 's/^main /as -v: main /p'

# gcc -v prints the commands it runs, which include the output file name and
# the macros that goto-gcc adds, but the version only once.
gcc -v -c ../main.c -o native.o > native.out 2>&1
goto-gcc -v -c ../main.c -o goto.o > goto.out 2>&1
if [ "$(grep -c -i version native.out)" = "$(grep -c -i version goto.out)" ]
then
  echo "same: number of version lines of gcc -v -c"
fi
grep -i goto-cc goto.out
goto-instrument --list-goto-functions goto.o | sed -n 's/^main /gcc -v: main /p'
