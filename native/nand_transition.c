/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
#include "nand_transition.h"
#include "nand_alu.h"
#include "nand_codec.h"

void nand_machine_reset(NandMachine *m) {
    nand_registers_reset(&m->regs);
    nand_memory_reset(&m->mem);
    m->pc = 0;
    m->halted = 0;
    m->trap = 0;
}

void nand_machine_step(NandMachine *m) {
    uint16_t w;
    NandRaw raw;
    NandInstr in;
    uint32_t addr;

    if (m->halted) {
        return;
    }
    /* Fetch is in range by construction: pc is uint16_t, mem has
     * exactly 65,536 cells. */
    w = m->mem.cell[m->pc];
    m->pc = (uint16_t)(m->pc + 1);
    raw = nand_raw_decode(w);
    in = nand_decode(raw);

    switch (in.op) {
        case NAND_OP_NAND:
            nand_registers_write(&m->regs, in.dst,
                nand_alu_nand(nand_registers_read(&m->regs, in.a),
                    nand_registers_read(&m->regs, in.b)));
            break;
        case NAND_OP_HALT:
            m->halted = 1;
            break;
        case NAND_OP_LOAD: {
            uint16_t v = 0;
            addr = nand_registers_read(&m->regs, in.a) + (uint32_t)in.b;
            if (nand_memory_read(&m->mem, addr, &v) != 0) {
                m->trap = 1;
                m->halted = 1;
            } else {
                nand_registers_write(&m->regs, in.dst, (uint32_t)v);
            }
            break;
        }
        case NAND_OP_STORE:
            addr = nand_registers_read(&m->regs, in.a) + (uint32_t)in.b;
            if (nand_memory_write(&m->mem, addr,
                    (uint16_t)(nand_registers_read(&m->regs, in.dst) & 0xFFFF)) != 0) {
                m->trap = 1;
                m->halted = 1;
            }
            break;
        case NAND_OP_LDI:
            nand_registers_write(&m->regs, in.dst, (uint32_t)in.imm8);
            break;
        case NAND_OP_JMP:
            m->pc = (uint16_t)(nand_registers_read(&m->regs, in.a) & 0xFFFF);
            break;
        case NAND_OP_JZ:
            if (nand_registers_read(&m->regs, in.dst) == 0) {
                m->pc = (uint16_t)(nand_registers_read(&m->regs, in.a) & 0xFFFF);
            }
            break;
        default: /* op 7..15 */
            m->trap = 1;
            m->halted = 1;
            break;
    }
}
