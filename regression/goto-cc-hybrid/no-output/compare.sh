# Runs gcc and then the goto-cc personality that the test descriptor names
# first with the remaining arguments. Reports whether both print the same, and
# the exit status of the goto-cc personality and the files that it wrote.

tool=$1
shift

gcc "$@" > native.out 2>&1
"$tool" "$@" > goto.out 2>&1
echo "status: $?"

if cmp -s native.out goto.out; then
  echo "same output as gcc"
else
  echo "output differs from gcc:"
  diff native.out goto.out | head -n 5
fi
rm native.out goto.out

for file in *; do
  [ "$file" = bin ] && continue
  echo "written: $file"
done
