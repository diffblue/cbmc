if("${CMAKE_SYSTEM_NAME}" STREQUAL "Darwin")
  # Hybrid binaries on macOS are not ELF files, and ld is not GNU ld. gcc is
  # clang, which does not support gcc-only options (e.g. --target-help).
  set(not_gnu_ld -X gnu-ld-only -X gcc-only)
else()
  set(not_gnu_ld "")
endif()

add_test_pl_tests(
  "${CMAKE_CURRENT_SOURCE_DIR}/chain.sh \
   $<TARGET_FILE:goto-cc> \
   $<TARGET_FILE:cbmc> \
   $<TARGET_FILE:goto-instrument>"
  ${not_gnu_ld})
