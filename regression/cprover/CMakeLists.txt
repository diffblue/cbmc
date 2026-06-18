find_program(Z3_EXISTS "z3")
if(Z3_EXISTS)
    add_test_pl_tests(
        "$<TARGET_FILE:cprover>"
    )

    # Re-run the CORE tests with z3 as external SMT2 solver.
    add_test_pl_profile(
        "cprover-z3"
        "$<TARGET_FILE:cprover> --external-smt2-solver z3"
        "-C;-X;broken-smt-backend;-X;thorough-smt-backend;-X;broken-z3-smt-backend;-X;thorough-z3-smt-backend;-s;z3"
        "CORE"
    )
else()
    add_test_pl_tests(
        "$<TARGET_FILE:cprover>" -X smt-backend
    )
endif()
