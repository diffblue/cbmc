add_library(miniz
    ${CBMC_SOURCE_DIR}/third-party/miniz-3.0.2/miniz.cpp
    ${CBMC_SOURCE_DIR}/third-party/miniz-3.0.2/miniz.h
)

generic_includes(miniz)

target_include_directories(miniz
    PUBLIC
    ${CBMC_SOURCE_DIR}/third-party/miniz-3.0.2
)
