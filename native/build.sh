#!/bin/sh
# SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
# Build + run the native NaNd Sharp core tests. Freestanding C11 core,
# no external dependencies. Usage: ./build.sh
set -e
cd "$(dirname "$0")"
CC="${CC:-gcc}"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -pedantic -I. \
    -o test_nand test_nand.c \
    nand_codec.c nand_registers.c nand_memory.c nand_alu.c \
    nand_transition.c nand_vm.c nand_assembler.c nand_disassembler.c \
    nand_loader.c
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -pedantic -I. \
    -o nand_run nand_run.c \
    nand_codec.c nand_registers.c nand_memory.c nand_alu.c \
    nand_transition.c nand_vm.c nand_assembler.c nand_disassembler.c \
    nand_loader.c
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -pedantic -I. \
    -o nand_stepdiff nand_stepdiff.c \
    nand_codec.c nand_registers.c nand_memory.c nand_alu.c \
    nand_transition.c nand_vm.c nand_assembler.c nand_disassembler.c \
    nand_loader.c
./test_nand ../tests/golden
