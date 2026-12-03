#!/bin/sh
# SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
# Build and run the exit42 ELF header test. No Python, no network.
set -e
cd "$(dirname "$0")"
g++ -std=c++20 -O2 -Wall -Wextra -Werror -pedantic \
  test_exit42_elf.cpp -o test_exit42_elf
./test_exit42_elf
