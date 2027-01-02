# Writes main.s with goto-gcc -S and an assembler my-as that prints
# "running my-as" and runs the native assembler. Then runs goto-as with the
# arguments that the test descriptor passes, prints its exit status, and
# reports whether out.o contains a goto binary with function main.

goto-gcc -S ../main.c -o main.s

cat > my-as <<'END'
#!/bin/sh
echo "running my-as"
exec as "$@"
END
chmod +x my-as

goto-as "$@"
echo "status: $?"

if goto-instrument --list-goto-functions out.o 2>/dev/null | grep -q '^main '
then
  echo "goto binary: out.o"
fi
