# CDCL Boolean SAT Solver (Pure Python)

A complete, zero-dependency Conflict-Driven Clause Learning (CDCL) SAT solver written in pure Python 3.12 standard library, complete with problem encoders and independent solution verifiers.

## Architecture & Algorithms

- **Two-Watched-Literal (2WL) Unit Propagation** (`CDCLSolver._propagate`): Maintains two watched literals per non-unit clause using MiniSat's inverted watch lists (`watches[p]` watches clauses containing `¬p`), avoiding clause scans during backtracking and enabling fast Boolean Constraint Propagation (BCP).
- **Implication Graph & 1-UIP Conflict Analysis** (`CDCLSolver._analyze`): Traces the implication trail backwards from each conflict to derive the First Unique Implication Point (1-UIP) asserting clause.
- **Recursive Learned Clause Minimization** (`CDCLSolver._lit_redundant`): MiniSat-style recursive self-subsuming resolution with 64-bit abstract decision-level pruning to shrink learned clauses before insertion.
- **Non-Chronological Backjumping** (`CDCLSolver._cancel_until`): Jumps directly to the assertion level (the second-highest decision level in the learned clause) and immediately unit-propagates the asserting literal.
- **VSIDS Branching Heuristic & Binary Max-Heap** (`VarOrderHeap`): Indexed binary max-heap supporting $O(\log V)$ priority updates, exponential activity decay (`var_decay = 0.95`), and overflow rescaling.
- **Phase Saving & Luby Restarts** (`luby`): Records each variable's last polarity on backtrack and restarts on the optimal Luby sequence ($1, 1, 2, 1, 1, 2, 4, \dots \times \text{base}$) while preserving learned clauses, VSIDS activities, and saved phases.
- **DIMACS CNF Parser & Serializer** (`parse_dimacs`, `to_dimacs`): Standard `p cnf <vars> <clauses>` reader/writer verified via round-trip encoding.

## Built-in Benchmarks & Independent Verifiers

1. **Hard 9×9 Sudoku**: Arto Inkala's "World's Hardest Sudoku" (729 variables, 12,009 clauses, round-tripped through DIMACS CNF).
2. **12-Queens**: All-queens placement on a 12×12 board (144 variables, 2,620 clauses).
3. **Graph 3-Coloring**: Petersen graph (SAT) and $K_4$ clique (UNSAT).
4. **Pigeonhole Principle (PHP-5)**: 6 pigeons into 5 holes (30 variables, 81 clauses — proven UNSAT).
5. **Random 3-SAT at Phase Transition**: 8 seeded instances at clause-to-variable ratio $4.26$ (50 variables, 213 clauses), checking both SAT and UNSAT instances with full clause verification.

## Usage

```bash
python3 cdcl_sat.py
```

## Verified Output

```text
============================================================================
CDCL Boolean SAT Solver - Verification & Benchmark Suite
============================================================================

[1] Hard 9x9 Sudoku (DIMACS round-trip: 729 vars, 12009 clauses)
    Result: SAT (verified) | time=7.60ms | decisions=35 | conflicts=23 | props=2367 | min_lits=8
      8 1 2 | 7 5 3 | 6 4 9
      9 4 3 | 6 8 2 | 1 7 5
      6 7 5 | 4 9 1 | 2 8 3
      ------+-------+------
      1 5 4 | 2 3 7 | 8 9 6
      3 6 9 | 8 4 5 | 7 2 1
      2 8 7 | 1 6 9 | 5 3 4
      ------+-------+------
      5 2 1 | 9 7 4 | 3 6 8
      4 3 8 | 5 2 6 | 9 1 7
      7 9 6 | 3 1 8 | 4 5 2

[2] 12-Queens (144 vars, 2620 clauses)
    Result: SAT (verified) | time=11.62ms | decisions=244 | conflicts=108 | props=3269
    Columns by row: [3, 7, 4, 10, 5, 9, 11, 0, 2, 6, 8, 1]

[3] Graph 3-Coloring - Petersen Graph (30 vars, 85 clauses)
    Result: SAT (verified) | time=0.04ms | decisions=7 | conflicts=0
    Node colors (0..9): [1, 0, 1, 0, 2, 0, 2, 2, 1, 0]
    K4 3-Coloring check: UNSAT (verified) | time=0.12ms | conflicts=7

[4] Pigeonhole Principle PHP-5 (6 pigeons, 5 holes | 30 vars, 81 clauses)
    Result: UNSAT (proven) | time=5.69ms | decisions=164 | conflicts=139 | restarts=1 | learned=138 | min_lits=116

[5] Random 3-SAT at Phase Transition (50 vars, 213 clauses, ratio=4.26)
    seed= 1 | UNSAT            | time=  1.57ms | conflicts=  40 | learned=  39 | restarts= 0 | min_lits=  29
    seed= 2 | SAT   (verified) | time=  0.67ms | conflicts=  13 | learned=  13 | restarts= 0 | min_lits=   7
    seed= 3 | SAT   (verified) | time=  0.77ms | conflicts=  15 | learned=  15 | restarts= 0 | min_lits=  18
    seed= 4 | SAT   (verified) | time=  1.20ms | conflicts=  30 | learned=  30 | restarts= 0 | min_lits=  41
    seed= 5 | SAT   (verified) | time=  1.84ms | conflicts=  35 | learned=  35 | restarts= 0 | min_lits=  38
    seed= 6 | UNSAT            | time=  0.93ms | conflicts=  23 | learned=  22 | restarts= 0 | min_lits=  16
    seed= 7 | SAT   (verified) | time=  0.41ms | conflicts=   8 | learned=   8 | restarts= 0 | min_lits=   7
    seed= 8 | SAT   (verified) | time=  0.27ms | conflicts=   3 | learned=   3 | restarts= 0 | min_lits=   0
    Summary: 6 SAT, 2 UNSAT across 8 instances (total 7.67ms)

All CDCL SAT solver benchmarks and verifications PASSED.
```
