# goto-gcc, goto-ld and goto-as first write a goto binary to each output file.
# They then move it to <output file>.goto-cc-saved, run the native tool, which
# writes the output file, and merge the goto binary into the output file. Each
# case makes a step after the move fail, and then lists the *.goto-cc-saved
# files that remain.

run()
{
  "$@"
  echo "$1 exit status: $?"
}

case "$1" in
  compile)
    # The native compiler fails. The output file is in another directory.
    mkdir sub
    run goto-gcc --native-compiler false -c ../main.i -o sub/main.o
    ;;
  merge)
    # The native compiler writes no object files, so merging the goto binary
    # into main.o fails, and other.o is not merged.
    run goto-gcc --native-compiler true -c ../main.i ../other.i
    ;;
  link)
    # The native linker fails, as undefined_function has no definition.
    run goto-gcc ../undefined.i -o undefined
    ;;
  rename)
    # Moving the goto binary of other.o aside fails, after that of main.o has
    # been moved aside.
    mkdir other.o.goto-cc-saved
    run goto-gcc -c ../main.i ../other.i
    rmdir other.o.goto-cc-saved
    ;;
  terminated)
    # goto-gcc is terminated while the native compiler runs.
    run goto-gcc --native-compiler ../terminate_parent.sh -c ../main.i
    ;;
  ld)
    # The native linker fails.
    goto-gcc -c ../main.i -o main.o
    run goto-ld --native-linker false -r main.o -o linked.o
    ;;
  as)
    # The native assembler fails, as the first line is not an instruction.
    goto-gcc -S ../main.i -o main.s
    { echo not_an_instruction; cat main.s; } > invalid.s
    run goto-as invalid.s -o main.o
    ;;
  *)
    echo "unknown case: $1"
    exit 1
    ;;
esac

find . -name '*.goto-cc-saved' | sed 's/^/remains: /'
