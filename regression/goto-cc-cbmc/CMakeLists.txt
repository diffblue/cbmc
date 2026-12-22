if(WIN32)
    set(is_windows true)
else()
    set(is_windows false)
endif()

if("${CMAKE_CXX_COMPILER_ID}" STREQUAL "MSVC")
  set(gcc_only -X gcc-only)
else()
  set(gcc_only "")
endif()

# Tests tagged x86-host need goto-cc, which compiles for the architecture of
# the host, to compile for x86.
if(CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64|amd64|i[3-6]86)$")
  set(x86_host "")
else()
  set(x86_host -X x86-host)
endif()

add_test_pl_tests(
    "${CMAKE_CURRENT_SOURCE_DIR}/chain.sh $<TARGET_FILE:goto-cc> $<TARGET_FILE:cbmc> ${is_windows}"
    ${gcc_only} ${x86_host}
)
