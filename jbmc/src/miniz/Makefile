SRC = miniz.cpp \
      # Empty last line

INCLUDES= -I ../$(CPROVER_DIR)/src

include ../config.inc
include ../$(CPROVER_DIR)/src/config.inc
include ../$(CPROVER_DIR)/src/common

# the miniz sources are in third-party/
vpath miniz.cpp ../$(CPROVER_DIR)/third-party/miniz-3.0.2

CLEANFILES = miniz$(OBJEXT)

all: miniz$(OBJEXT)

###############################################################################
