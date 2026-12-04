# liquidops-nand

**NAND# array language · 16-bit instruction encoding · 32-bit virtual machine · Haskell · C11 · Coq**

![Haskell](https://img.shields.io/badge/Haskell-5e5086?logo=haskell&logoColor=white) ![C11](https://img.shields.io/badge/C11-00599C?logo=c&logoColor=white) ![Coq](https://img.shields.io/badge/Coq-formal%20verification-9B4A24) [![License](https://img.shields.io/badge/License-AGPL--3.0--only-blue)](LICENSE)

`liquidops-nand` implements a NAND-based instruction set, a Boolean array language, symbolic computation over GF(2), a freestanding C11 virtual machine, and a Coq library for machine semantics, finite-field arithmetic and number theory.

NAND# expressions compile to little-endian machine code. The Haskell and C11 runtimes consume the same instruction encoding. The formal development covers encoding and decoding, register invariants, transition semantics, refinement, termination, Boolean functional completeness, modular arithmetic, Fermat's little theorem and Pocklington primality certificates.

## Index

- [Instruction set](#instruction-set)
- [Boolean algebra](#boolean-algebra)
- [NAND#](#nand)
- [Arithmetic circuits](#arithmetic-circuits)
- [Symbolic computation](#symbolic-computation)
- [Native runtime](#native-runtime)
- [Finite-field arithmetic](#finite-field-arithmetic)
- [Number theory](#number-theory)
- [Formal development](#formal-development)
- [Verification](#verification)
- [Source reference](#source-reference)
- [Build](#build)
- [License](#license)

```mermaid
flowchart TD
    S["NAND# source"] --> P["Parser / type checker"]
    P --> E["Reference evaluator"]
    P --> I["Typed array IR"]
    I --> L["NAND expansion / linear-scan allocation"]
    L --> A["ISA instructions"]
    A --> B["16-bit LE binary"]
    B --> H["Haskell VM"]
    B --> C["C11 VM"]
    H --> D["Instruction-level differential traces"]
    C --> D
    E -.-> H
    Q["Coq machine semantics"] --> X["OCaml extraction"]
    Q -.-> A
    F["GF(2) / ANF / DAG"] --> L
    M["Coq finite-field arithmetic"] --> N["Fermat / Pocklington / Euler"]
```

## Instruction set

### Architectural state

| Component | Representation |
| :--- | :--- |
| General-purpose registers | 16 × unsigned 32-bit words |
| Zero register | `R0`, writes discarded |
| Memory | 65,536 × unsigned 16-bit cells (128 KiB) |
| Program counter | Unsigned 16-bit word |
| Termination state | `halted`, `trap` |
| Instruction width | 16 bits |
| Serialization | Little-endian |
| Boolean ALU | Bitwise NAND |

The machine state is $(R,M,pc,h,t)$, with $R\in(\mathbb Z/2^{32}\mathbb Z)^{16}$, $M\in(\mathbb Z/2^{16}\mathbb Z)^{65536}$, $pc\in\mathbb Z/2^{16}\mathbb Z$ and Boolean halt and trap flags. Register writes preserve $R_0=0$.

### Binary encoding

```text
 15          12 11           8 7            4 3            0
┌──────────────┬──────────────┬──────────────┬──────────────┐
│      OP      │     DST      │       A      │       B      │
└──────────────┴──────────────┴──────────────┴──────────────┘
      4 bits         4 bits         4 bits         4 bits
```

For four unsigned nibble fields, the encoding is

$$w=2^{12}op+2^8d+2^4a+b.$$

The following C expresses the binary layout:

```c
uint16_t word = (uint16_t)((op << 12) | (dst << 8) |
                           (a << 4) | b);
uint8_t opcode = (word >> 12) & 0x0f;
uint8_t rd     = (word >>  8) & 0x0f;
uint8_t ra     = (word >>  4) & 0x0f;
uint8_t rb     =  word        & 0x0f;
```

| Opcode | Mnemonic | Operation |
| :---: | :--- | :--- |
| `0x0` | `NAND` | $R_d\gets\neg(R_a\land R_b)$, bitwise over 32 bits |
| `0x1` | `HALT` | Set halt flag |
| `0x2` | `LOAD` | Read a 16-bit memory cell at a checked effective address |
| `0x3` | `STORE` | Write a 16-bit memory cell at a checked effective address |
| `0x4` | `LDI` | Load immediate |
| `0x5` | `JMP` | Unconditional control transfer |
| `0x6` | `JZ` | Conditional control transfer on zero |
| `0x7`–`0xF` | Invalid | Trap |

For `LOAD` and `STORE`, the effective address is the integer sum $R_a+b$. An address outside `0..65535` traps without updating the destination. Address checking precedes the memory operation.

### Machine-code examples

| Instruction fields | Word | Bytes on disk |
| :--- | :---: | :---: |
| `NAND R1, R2, R3` | `0x0123` | `23 01` |
| `NAND R4, R1, R1` | `0x0411` | `11 04` |
| `NAND R0, R0, R0` | `0x0000` | `00 00` |
| `HALT` | `0x1000` | `00 10` |
| Invalid opcode `0xF` | `0xF000` | `00 F0` |

Example: if `R2=0x0000FFFF` and `R3=0x00FF00FF`, the first instruction sets `R1=0xFFFFFF00`. The second sets `R4=0x000000FF`. The third computes a result but leaves `R0=0`.

Encoding and machine semantics: [`ISA.hs`](src/LiquidOps/ISA.hs), [`NandEncoding.v`](coq/NandEncoding.v), [`NandDecoding.v`](coq/NandDecoding.v), [`NandInstruction.v`](coq/NandInstruction.v), [`NandTransition.v`](coq/NandTransition.v).

## Boolean algebra

$$a\uparrow b=\neg(a\land b).$$

| $a$ | $b$ | $a\uparrow b$ |
| ---: | ---: | ---: |
| 0 | 0 | 1 |
| 0 | 1 | 1 |
| 1 | 0 | 1 |
| 1 | 1 | 0 |

Derived gates:

```text
NOT a       = NAND(a,a)
AND a b     = NAND(NAND(a,b), NAND(a,b))
OR  a b     = NAND(NAND(a,a), NAND(b,b))
XOR a b     = NAND(NAND(a,t), NAND(b,t)), t = NAND(a,b)
MUX s a b   = NAND(NAND(s,a), NAND(NOT(s),b))
ONE x       = NAND(x,NOT(x))
ZERO x      = NOT(ONE(x))
```

The NAND function generates all 16 Boolean functions of two variables. In the Boolean ring over GF(2), each function has a unique representation in the basis $\{1,a,b,ab\}$.

| Truth vector `00,01,10,11` | Function | Polynomial |
| :---: | :--- | :--- |
| `0000` | Zero | $0$ |
| `0001` | AND | $ab$ |
| `0010` | $a\land\neg b$ | $a+ab$ |
| `0011` | Projection $a$ | $a$ |
| `0100` | $\neg a\land b$ | $b+ab$ |
| `0101` | Projection $b$ | $b$ |
| `0110` | XOR | $a+b$ |
| `0111` | OR | $a+b+ab$ |
| `1000` | NOR | $1+a+b+ab$ |
| `1001` | XNOR | $1+a+b$ |
| `1010` | NOT $b$ | $1+b$ |
| `1011` | $b\Rightarrow a$ | $1+b+ab$ |
| `1100` | NOT $a$ | $1+a$ |
| `1101` | $a\Rightarrow b$ | $1+a+ab$ |
| `1110` | NAND | $1+ab$ |
| `1111` | One | $1$ |

Source: [`NAND.hs`](src/LiquidOps/NAND.hs), [`NandBoolean.v`](coq/NandBoolean.v), [`NandCompleteness.v`](coq/NandCompleteness.v).

## NAND#

NAND# is an array language over Boolean values with explicit rank and shape. Scalar values have rank zero. Array expressions lower through element-wise NAND expansion and register allocation.

The semantic contract in [`nandsharp-language.txt`](spec/nandsharp-language.txt) is:

```text
EVAL(e) = EXECUTE(LOWER(e))
```

### Operators

| Construct | Semantics |
| :--- | :--- |
| `nand` | Element-wise NAND |
| `not` | Element-wise complement |
| `and`, `or`, `xor` | Derived element-wise Boolean operations |
| `mux` | Boolean selection |
| `reshape` | Reinterpret array shape |
| `transpose` | Transpose array axes |
| `reduce nand` | NAND reduction in the specified evaluation order |
| Array literals | Shaped Boolean values |
| `let` | Bind an expression |
| `emit` | Observe the resulting value |
| `assert` | Test a Boolean condition; false branches to a trap word |

Rank-zero Boolean operands broadcast over array operands. For an array with shape $(d_1,\dots,d_k)$ the logical element count is $\prod_i d_i$. A reshape preserves that count. Transposition changes the mapping between multidimensional indices and logical elements.

NAND is not associative: $(0\uparrow0)\uparrow1=0$, but $0\uparrow(0\uparrow1)=1$. Consequently a NAND reduction follows its specified grouping rather than arbitrary reassociation.

### Lowering

```text
source text
    │
    ├── parse / type / shape
    ▼
explicit-shape intermediate representation
    │
    ├── scalar broadcast
    ├── element-wise expansion
    ├── derived Boolean gate lowering
    ├── linear-scan allocation: R1 ... R15
    ▼
NAND ISA instruction list
    │
    ├── encode as little-endian words
    ▼
binary program
```

The register allocator reserves `R0`. The register-resident lowering maps shaped expressions to scalar operations and reuses registers according to live intervals. Source assertions lower to a conditional branch targeting an invalid-opcode instruction.

For example, the four-gate XOR expression admits the following instruction sequence with inputs in `R1` and `R2`:

```text
NAND R3, R1, R2       ; t = a NAND b
NAND R4, R1, R3       ; u = a NAND t
NAND R5, R2, R3       ; v = b NAND t
NAND R6, R4, R5       ; result = u NAND v
HALT
```

This is an illustrative ISA sequence, encoded as `0312 0413 0523 0645 1000`. The corresponding little-endian byte stream is `12 03 13 04 23 05 45 06 00 10`.

[`NANDSharp.hs`](src/LiquidOps/NANDSharp.hs) implements the language frontend, evaluator and lowering. [`FSL.hs`](src/LiquidOps/FSL.hs) and [`nandsharp-vm.fsl`](spec/nandsharp-vm.fsl) contain the formal specification language checks.

## Arithmetic circuits

A half adder computes $s=a\oplus b$ and $c=ab$. A full adder computes

$$s=a+b+c_{in},\qquad c_{out}=ab+ac_{in}+bc_{in}$$

where the polynomial operations are over GF(2).

A full adder can be represented with nine NAND operations:

```text
t1    = NAND(a,b)
t2    = NAND(a,t1)
t3    = NAND(b,t1)
x     = NAND(t2,t3)
t4    = NAND(x,cin)
t5    = NAND(x,t4)
t6    = NAND(cin,t4)
sum   = NAND(t5,t6)
carry = NAND(t1,t4)
```

```mermaid
flowchart LR
    A[a] --> G1[NAND]
    B[b] --> G1
    A --> G2[NAND]
    G1 --> G2
    B --> G3[NAND]
    G1 --> G3
    G2 --> X[NAND]
    G3 --> X
    X --> G4[NAND]
    C[cin] --> G4
    X --> G5[NAND]
    G4 --> G5
    C --> G6[NAND]
    G4 --> G6
    G5 --> S[sum: NAND]
    G6 --> S
    G1 --> K[carry: NAND]
    G4 --> K
```

For $n$-bit words $A$ and $B$, ripple carry satisfies

$$A+B+c_0=S+2^n c_n.$$

With $c_0=0$ this is unsigned addition. With $c_0=1$ and the second operand complemented, it yields two's-complement subtraction modulo $2^n$:

$$A+\neg B+1\equiv A-B\pmod{2^n}.$$

The historical `AddWords` circuit initializes its carry as `NAND(x, NOT(x))`, which equals one for every Boolean input. Its sum is therefore $A+B+1$ modulo $2^n$. [`NandAddWords.v`](coq/NandAddWords.v), [`NandDag.hs`](src/LiquidOps/NandDag.hs) and [`Anf.hs`](src/LiquidOps/Anf.hs) characterize this circuit using the full-adder recurrence and ANF. The preserved circuit and the zero-carry addition circuit have distinct arithmetic semantics.

## Symbolic computation

For Boolean variables $x_1,\ldots,x_n$, algebraic normal form represents a function as

$$f(x)=\bigoplus_{S\subseteq\{1,\ldots,n\}} c_S\prod_{i\in S}x_i,\qquad c_S\in\mathbb F_2.$$

The reduction rules are $x_i^2=x_i$ and $m+m=0$ for each monomial $m$. For example:

$$\operatorname{NAND}(a,b)=1+ab,$$
$$\operatorname{NAND}(\operatorname{NAND}(a,b),\operatorname{NAND}(a,b))=ab.$$

This follows by reducing $1+(1+ab)^2$ in the Boolean ring.

| Module | Representation |
| :--- | :--- |
| [`Symbolic.hs`](src/LiquidOps/Symbolic.hs) | Symbolic machine expressions |
| [`Anf.hs`](src/LiquidOps/Anf.hs) | GF(2) polynomial normal forms |
| [`NandDag.hs`](src/LiquidOps/NandDag.hs) | NAND gate DAGs and arithmetic circuits |
| [`SymPath.hs`](src/LiquidOps/SymPath.hs) | Symbolic execution with path conditions |
| [`FSL.hs`](src/LiquidOps/FSL.hs) | Specification-language checks |

For a branch on a symbolic predicate $p$ under path condition $\Gamma$, the successor conditions are $\Gamma\land p$ and $\Gamma\land\neg p$. Polynomial normalization and path-conditioned analysis operate on the same Boolean semantics as the concrete machine.

## Native runtime

The `native/` directory implements the machine in freestanding C11. The kernel performs no dynamic allocation. The native source separates the codec, register file, memory, ALU, transition function, VM, assembler, disassembler and loader.

```mermaid
flowchart LR
    BIN["LE binary"] --> LOAD[Loader]
    LOAD --> DEC[Decoder]
    DEC --> STEP[Transition]
    STEP <--> REG[Registers]
    STEP <--> MEM[Memory]
    STEP --> ALU[NAND ALU]
    ALU --> STEP
    STEP --> TRACE[Step trace]
```

| Driver | Function |
| :--- | :--- |
| `test_nand` | Native unit and golden tests |
| `nand_run` | Native machine runner |
| `nand_stepdiff` | Instruction-level machine trace |
| [`build.sh`](native/build.sh) | Compiler and test driver |
| [`stepdiff.sh`](native/stepdiff.sh) | Haskell/C11 differential comparison |

The Haskell and C11 implementations use identical binary fixtures. The per-instruction comparison observes machine transitions, not only final results.

## Finite-field arithmetic

[`NandBlackLinalg.v`](coq/NandBlackLinalg.v) develops modular addition, subtraction, double-and-add multiplication, square-and-multiply exponentiation and Fermat inversion. Arithmetic over a prime modulus $p$ operates on residues in $\{0,\ldots,p-1\}$.

| Operation | Mathematical specification |
| :--- | :--- |
| `fp_add a b p` | $(a+b)\bmod p$ |
| `fp_sub a b p` | $(a-b)\bmod p$ |
| `fp_mul a b p` | $ab\bmod p$ |
| `fp_pow a e p` | $a^e\bmod p$ |
| `fp_inv a p` | $a^{p-2}\bmod p$, for prime $p$ and nonzero residue $a$ |

### Double-and-add

The recursive multiplication state consists of a multiplicand $a$, multiplier $b$, modulus $p$, accumulator $r$, and iteration budget $n$.

```coq
Fixpoint fp_mul_bits (a b p res : nat) (n : nat) : nat :=
  match n with
  | 0 => res
  | S n' =>
      if Nat.eqb b 0 then res
      else fp_mul_bits (fp_add a a p) (Nat.div2 b) p
                       (if Nat.odd b then fp_add res a p else res) n'
  end.
```

Write $b=2q+\epsilon$, where $\epsilon\in\{0,1\}$. The successor is

$$(a,b,r)\mapsto(2a\bmod p,q,(r+\epsilon a)\bmod p).$$

The conserved residue is $r+ab\pmod p$. At $b=0$, the accumulator contains the product. The corresponding Coq invariant and closed-form result are:

```coq
Lemma fp_mul_bits_correct : forall n a b p res,
  0 < p -> a < p -> res < p -> b < 2 ^ n ->
  fp_mul_bits a b p res n = (res + a * b) mod p.

Lemma fp_mul_closed : forall a b p, 0 < p ->
  fp_mul a b p = (a * b) mod p.
```

### Square-and-multiply

For exponentiation, the conserved residue is $rb^e\pmod p$. Writing $e=2q+\epsilon$ gives the successor

$$(b,e,r)\mapsto(b^2\bmod p,q,rb^\epsilon\bmod p).$$

```coq
Lemma fp_pow_bits_correct : forall n base exp p res,
  0 < p -> base < p -> res < p -> exp < 2 ^ n ->
  fp_pow_bits base exp p res n = (res * base ^ exp) mod p.

Lemma fp_pow_closed : forall base exp p, 0 < p ->
  fp_pow base exp p = (base ^ exp) mod p.
```

Both loop counters decrease under integer halving. The multiplication and exponentiation algorithms require logarithmically many iterations in their respective counters.

### Machine-width safety

For normalized residues $0\le a,b<p<2^{62}$, the integer sum is strictly below $2^{63}$. Modular addition therefore fits in an unsigned 64-bit intermediate without overflow.

```coq
Lemma width_safe_add : forall a b p, p < 2 ^ 62 -> a < p -> b < p ->
  a + b < 2 ^ 64.
```

| Declaration | Property |
| :--- | :--- |
| `fp_add_closed`, `fp_sub_closed` | Modular arithmetic correspondence |
| `fp_mul_bits_correct`, `fp_mul_closed` | Multiplication invariant and result |
| `fp_pow_bits_correct`, `fp_pow_closed` | Exponentiation invariant and result |
| `fp_mul_bound`, `fp_pow_bound` | Residue bounds |
| `width_safe_add`, `width_safe_fp` | Machine-width arithmetic |
| `mul_terminates`, `pow_terminates` | Decreasing loop counters |
| `fp_add_comm`, `fp_add_assoc` | Additive laws |
| `fp_mul_comm`, `fp_mul_assoc`, `fp_mul_add_distr` | Multiplicative laws |

## Number theory

### Fermat's little theorem

[`NandFermat.v`](coq/NandFermat.v) establishes modular cancellation through Bézout's identity and proves that multiplication by a nonzero residue permutes the nonzero residues of a prime field.

For prime $p$ and $p\nmid a$, multiplication by $a$ is a permutation of $1,2,\ldots,p-1$. Taking the product of these residues yields

$$a^{p-1}(p-1)!\equiv(p-1)!\pmod p.$$

Cancellation of the nonzero product yields $a^{p-1}\equiv1\pmod p$.

```coq
Lemma fermat_little : forall (p : nat) (a : Z),
  (2 <= p)%nat -> prime (Z.of_nat p) -> ~ (Z.of_nat p | a)%Z ->
  (a ^ Z.of_nat (p - 1)) mod (Z.of_nat p) = 1.

Lemma fp_inv_correct_unconditional : forall a p,
  (2 <= p)%nat -> prime (Z.of_nat p) -> ~ (Z.of_nat p | Z.of_nat a)%Z ->
  fp_mul (fp_inv a p) a p = 1%nat.
```

| Declaration | Mathematical object |
| :--- | :--- |
| `mod_cancel` | Cancellation modulo a coprime modulus |
| `residues`, `residues_nodup` | Enumeration of nonzero residues |
| `mul_perm` | Multiplication permutation |
| `zprod_perm` | Product invariance under permutation |
| `fermat_little` | Fermat's little theorem |
| `fp_inv_correct_unconditional` | Inversion under primality and nondivisibility |

### Pocklington primality certificates

[`NandPocklington.v`](coq/NandPocklington.v) develops multiplicative-order divisibility, binary modular exponentiation and generalized Pocklington soundness. For distinct prime factors $q$ of $p-1$ with witnesses $a_q$, the certificate conditions are

$$a_q^{p-1}\equiv1\pmod p,$$

$$\gcd(a_q^{(p-1)/q}-1,p)=1.$$

If $F$ is the product of the certified factors and $F^2>p$, these conditions establish primality. The single-factor case has the following statement:

```coq
Lemma pocklington_sound : forall (p q a : Z),
  (2 < p)%Z -> (1 < q)%Z -> prime q -> (q | p - 1)%Z ->
  (a ^ (p - 1)) mod p = 1%Z ->
  Z.gcd (a ^ ((p - 1) / q) - 1) p = 1%Z ->
  (p < q * q)%Z -> prime p.
```

The binary modular exponentiation implementation satisfies:

```coq
Lemma modpow_correct : forall (a e m : Z),
  (0 <= e)%Z -> (m <> 0)%Z -> modpow a e m = (a ^ e) mod m.
```

The library contains primality and inverse declarations for the following moduli:

| Modulus | Primality theorem | Inverse theorem |
| ---: | :--- | :--- |
| 148,721 | `prime_148721` | `fp_inv_148721` |
| 500,000,003 | `prime_500000003` | `fp_inv_500000003` |
| 1,000,000,007 | `prime_1000000007` | `fp_inv_1000000007` |

```coq
Lemma fp_inv_1000000007 : forall a : nat,
  ~ (1000000007 | Z.of_nat a)%Z ->
  fp_mul (fp_inv a (Z.to_nat 1000000007))
    a (Z.to_nat 1000000007) = 1%nat.
```

### Euler totient, multiplicative order and Fermat numbers

| Module | Mathematical domain |
| :--- | :--- |
| [`EulerTotient.v`](coq/EulerTotient.v) | Euler totient and reduced residue systems |
| [`MultiplicativeOrder.v`](coq/MultiplicativeOrder.v) | Orders of units under modular multiplication |
| [`FermatNumbers.v`](coq/FermatNumbers.v) | Fermat numbers $F_n=2^{2^n}+1$ |
| [`FermatFactorization.v`](coq/FermatFactorization.v) | Factorization of Fermat numbers |

The totient $\varphi(m)$ counts residues coprime to $m$. The multiplicative order $\operatorname{ord}_m(a)$ is the least positive $k$ for which $a^k\equiv1\pmod m$, when $\gcd(a,m)=1$. The order divides every positive exponent giving the identity.

Fermat numbers satisfy the product identity

$$F_n-2=\prod_{j=0}^{n-1}F_j.$$

It follows that distinct Fermat numbers are pairwise coprime. The arithmetic identity does not require primality of the Fermat numbers.

## Formal development

The machine model and arithmetic library reside in [`coq/`](coq/). The development uses Coq's kernel to check proof terms. Assumption-checking files and ADR receipts reside beside their associated developments.

| Module | Subject |
| :--- | :--- |
| [`NandBitVector.v`](coq/NandBitVector.v) | Bit-vector representation |
| [`NandBoolean.v`](coq/NandBoolean.v) | Boolean operations |
| [`NandEncoding.v`](coq/NandEncoding.v) | Instruction encoding |
| [`NandDecoding.v`](coq/NandDecoding.v) | Instruction decoding |
| [`NandInstruction.v`](coq/NandInstruction.v) | Instruction datatype and semantics |
| [`NandRegisters.v`](coq/NandRegisters.v) | Register file and zero-register behavior |
| [`NandMemory.v`](coq/NandMemory.v) | Memory cells and access |
| [`NandTransition.v`](coq/NandTransition.v) | Machine transition relation |
| [`NandInvariant.v`](coq/NandInvariant.v) | `MachineWF` and state invariants |
| [`NandCompleteness.v`](coq/NandCompleteness.v) | All sixteen binary Boolean functions |
| [`NandRefinement.v`](coq/NandRefinement.v) | Machine refinement |
| [`NandTermination.v`](coq/NandTermination.v) | Termination properties |
| [`NandExtraction.v`](coq/NandExtraction.v) | OCaml extraction |
| [`NandSerialization.v`](coq/NandSerialization.v) | Binary serialization |
| [`NandAddWords.v`](coq/NandAddWords.v) | Full-adder DAG and carry initialization |
| [`NandBlackLinalg.v`](coq/NandBlackLinalg.v) | Modular arithmetic and loop invariants |
| [`NandFermat.v`](coq/NandFermat.v) | Fermat's little theorem and inversion |
| [`NandPocklington.v`](coq/NandPocklington.v) | Certificate soundness and primality |
| [`EulerTotient.v`](coq/EulerTotient.v) | Euler totient |
| [`MultiplicativeOrder.v`](coq/MultiplicativeOrder.v) | Multiplicative order |
| [`FermatNumbers.v`](coq/FermatNumbers.v) | Fermat numbers |
| [`FermatFactorization.v`](coq/FermatFactorization.v) | Fermat factorization |

```mermaid
flowchart TD
    B[Boolean algebra] --> C[Functional completeness]
    B --> A[Full adder and word arithmetic]
    V[Bit vectors] --> I[Encoding and decoding]
    I --> T[Machine transition]
    T --> W[MachineWF]
    T --> R[Refinement]
    T --> N[Termination]
    R --> X[Extraction]
    M[Modular arithmetic] --> F[Fermat theorem]
    F --> P[Pocklington soundness]
    P --> Q[Prime-field inverse theorems]
```

### Assumption checks

| File | Development |
| :--- | :--- |
| [`CheckAxEulerTotient.v`](coq/CheckAxEulerTotient.v) | Euler totient |
| [`CheckAxFermat.v`](coq/CheckAxFermat.v) | Fermat's little theorem |
| [`CheckAxFermatFactorization.v`](coq/CheckAxFermatFactorization.v) | Fermat factorization |
| [`CheckAxFermatNumbers.v`](coq/CheckAxFermatNumbers.v) | Fermat numbers |
| [`CheckAxMultiplicativeOrder.v`](coq/CheckAxMultiplicativeOrder.v) | Multiplicative order |

Audit records include [`ADR029-RECEIPT.txt`](coq/ADR029-RECEIPT.txt) and [`ADR033-RECEIPT.txt`](coq/ADR033-RECEIPT.txt).

## Verification

Verification ledger: [`native/proof-obligations.txt`](native/proof-obligations.txt), dated 2026-12-03.

| Suite | Result |
| :--- | :--- |
| Haskell package build | PASS |
| ISA conformance | 30/30 |
| Symbolic verification | 18/18 |
| Native C11 unit and golden tests | 27/27 |
| Haskell/C11 golden outputs | Identical |
| NAND# parser, lowering and VM | 30/30 + FSL checks |
| Lowered NAND# binary differential | 16/16 identical |
| Coq machine-development kernel check | PASS (15 modules) |
| AddWords arithmetic | PROVED |
| Per-instruction step differential | 21/21 identical |
| Minimal ELF checks | 30/30 |

The golden ISA binaries are in [`tests/golden/`](tests/golden/); lowered language binaries are in [`tests/nsharp/`](tests/nsharp/). The step comparison uses the Haskell and C11 machines on common instruction streams. The Coq development has its own kernel and assumption-checking receipts.

### Historical encoding and arithmetic records

| Property | Boolean encoding | Word encoding |
| :--- | :--- | :--- |
| Instruction fields | `3/4/4/5` | `4/4/4/4` |
| Register width | 1 bit | 32 bits |
| Memory cell width | 1 bit | 16 bits |

The historical Boolean machine uses a different binary format from the word machine. Its preserved arithmetic and encoding records are [`PH11D-ISA-001.md`](defects/PH11D-ISA-001.md) and [`PH11D-GF-002.md`](defects/PH11D-GF-002.md).

### ELF

The [`elf/`](elf/) directory contains a minimal x86-64 ELF demonstration returning exit status 42. `elf64.h` implements header and program-header validation with static assertions; `test_exit42_elf.cpp` contains the 30-check suite.

## Source reference

### Haskell library

| File | Responsibility |
| :--- | :--- |
| [`src/LiquidOps/NAND.hs`](src/LiquidOps/NAND.hs) | Boolean and bit-vector primitives |
| [`src/LiquidOps/ISA.hs`](src/LiquidOps/ISA.hs) | Codec, machine, transition and assembly |
| [`src/LiquidOps/NANDSharp.hs`](src/LiquidOps/NANDSharp.hs) | Array language frontend and lowering |
| [`src/LiquidOps/Symbolic.hs`](src/LiquidOps/Symbolic.hs) | Symbolic evaluation |
| [`src/LiquidOps/FSL.hs`](src/LiquidOps/FSL.hs) | Specification checks |
| [`src/LiquidOps/NandDag.hs`](src/LiquidOps/NandDag.hs) | Gate DAG and historical arithmetic |
| [`src/LiquidOps/Anf.hs`](src/LiquidOps/Anf.hs) | GF(2) normal form |
| [`src/LiquidOps/SymPath.hs`](src/LiquidOps/SymPath.hs) | Path-conditioned symbolic semantics |

### Command-line drivers

| Source | Cabal executable |
| :--- | :--- |
| [`app/Main.hs`](app/Main.hs) | `liquidops-nand-run` |
| [`app/IsaMain.hs`](app/IsaMain.hs) | `nand-isa-run` |
| [`app/SymMain.hs`](app/SymMain.hs) | `nand-sym-run` |
| [`app/NSharpMain.hs`](app/NSharpMain.hs) | `nand-sharp-run` |
| [`app/DefectMain.hs`](app/DefectMain.hs) | `nand-defect-run` |
| [`app/StepDiffMain.hs`](app/StepDiffMain.hs) | `nand-stepdiff-run` |

### Repository directories

```text
liquidops-nand/
├── LICENSE
├── liquidops-nand.cabal
├── README.md
├── app/
├── src/LiquidOps/
├── native/
│   ├── build.sh
│   ├── stepdiff.sh
│   ├── proof-obligations.txt
│   └── test_nand.c
├── coq/
├── spec/
│   ├── nandsharp-language.txt
│   └── nandsharp-vm.fsl
├── defects/
├── elf/
│   ├── build.sh
│   ├── elf64.h
│   ├── exit42.asm
│   ├── exit42_elf.h
│   ├── pasted.elf
│   └── test_exit42_elf.cpp
└── tests/
    ├── golden/
    └── nsharp/
```

## Build

### Haskell

GHC 9.4 or later is recommended. Package configuration: [`liquidops-nand.cabal`](liquidops-nand.cabal).

```sh
cabal build all
cabal run liquidops-nand-run
cabal run nand-isa-run
cabal run nand-sym-run
cabal run nand-sharp-run
cabal run nand-defect-run
cabal run nand-stepdiff-run
```

### C11

```sh
cd native
./build.sh
./stepdiff.sh
```

The native build produces `test_nand`, `nand_run` and `nand_stepdiff`. Use GCC or Clang with C11 support.

### Coq

Coq 8.18. Compile modules in import-dependency order. For the finite-field development:

```sh
cd coq
coqc NandBlackLinalg.v
coqc NandFermat.v
coqc NandPocklington.v
coqchk NandBlackLinalg NandFermat NandPocklington
```

For the machine development and other mathematical modules, follow their `Require Import` dependencies and the recorded build order in the verification ledger. The extraction module produces an OCaml representation of the formal machine.

### ELF

```sh
cd elf
./build.sh
./test_exit42_elf
```

## License

GNU Affero General Public License v3.0 only — [AGPL-3.0-only](LICENSE).
