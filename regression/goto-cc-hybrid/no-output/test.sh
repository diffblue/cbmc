# Runs the command that the test descriptor passes as arguments, prints its
# exit status, and lists the files that it wrote. For each of these files,
# also reports whether it contains a goto binary with function main.

"$@"
echo "status: $?"

for file in *; do
  [ "$file" = bin ] && continue
  echo "written: $file"
  if goto-instrument --list-goto-functions "$file" 2>/dev/null |
    grep -q '^main '
  then
    echo "goto binary: $file"
  fi
done
