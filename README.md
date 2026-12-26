# CDCL Boolean SAT Solver (Pure Python)

A zero-dependency Conflict-Driven Clause Learning (CDCL) SAT solver in pure Python 3.12 standard library, with RUP UNSAT proof generation, an independent unit-propagation proof checker, problem encoders, and independent model verifiers.

## Architecture

- **Two-Watched-Literal unit propagation** (`CDCLSolver._propagate`): MiniSat-style inverted watch lists avoid clause scans during backtracking.
- **1-UIP conflict analysis** (`CDCLSolver._analyze`): traces the implication trail backwards to derive the asserting clause.
- **Recursive clause minimization** (`CDCLSolver._lit_redundant`): self-subsuming resolution with abstract decision-level pruning.
- **Non-chronological backjumping** (`CDCLSolver._cancel_until`): jumps to the assertion level of the learned clause.
- **VSIDS, phase saving, Luby restarts** (`VarOrderHeap`, `luby`): indexed binary max-heap with activity decay, saved polarities, and the Luby restart sequence.
- **RUP proofs** (`CDCLSolver.proof`, `verify_rup_proof`): every learned clause is logged, and a separate watched-literal checker confirms each step by reverse unit propagation and that the empty clause is derived.
- **DIMACS I/O** (`parse_dimacs`, `to_dimacs`, `format_rup_proof`): standard CNF reader and writer, and 0-terminated proof output.

## Usage

```bash
python3 cdcl_sat.py
python3 cdcl_sat.py --cnf problem.cnf
python3 cdcl_sat.py --cnf problem.cnf --proof proof.rup
```

Without arguments the built-in benchmarks run: a hard Sudoku, 12-Queens, Petersen 3-coloring (SAT), K4 3-coloring, PHP-5, and 8 random 3-SAT instances at ratio 4.26. Every SAT model is checked against all clauses, and every UNSAT result (K4, PHP-5, random 3-SAT) is asserted VALID by `verify_rup_proof`. With `--cnf`, a SAT result prints a verified model and an UNSAT result prints a verified proof summary. `--proof` alone prints the proof to stdout, and `--proof PATH` writes it to a file.

## Verified Output

```text
CDCL Boolean SAT Solver - Verification & Benchmark Suite

[1] Hard 9x9 Sudoku (DIMACS round-trip: 729 vars, 12009 clauses)
    Result: SAT (verified) | time=7.98ms | decisions=35 | conflicts=23 | props=2367 | min_lits=8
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
    Result: SAT (verified) | time=12.73ms | decisions=244 | conflicts=108 | props=3269
    Columns by row: [3, 7, 4, 10, 5, 9, 11, 0, 2, 6, 8, 1]

[3] Graph 3-Coloring - Petersen Graph (30 vars, 85 clauses)
    Result: SAT (verified) | time=0.05ms | decisions=7 | conflicts=0
    Node colors (0..9): [1, 0, 1, 0, 2, 0, 2, 2, 1, 0]
    K4 3-Coloring check: UNSAT (RUP proof VALID, 7 steps) | time=0.14ms | conflicts=7

[4] Pigeonhole Principle PHP-5 (6 pigeons, 5 holes | 30 vars, 81 clauses)
    Result: UNSAT (RUP proof VALID, 139 steps) | time=6.30ms | decisions=164 | conflicts=139 | restarts=1 | learned=138 | min_lits=116

[5] Random 3-SAT at Phase Transition (50 vars, 213 clauses, ratio=4.26)
    seed= 1 | UNSAT (RUP VALID, 40 steps)   | time=  1.81ms | conflicts=  40 | learned=  39 | restarts= 0 | min_lits=  29
    seed= 2 | SAT   (verified)              | time=  0.78ms | conflicts=  13 | learned=  13 | restarts= 0 | min_lits=   7
    seed= 3 | SAT   (verified)              | time=  0.71ms | conflicts=  15 | learned=  15 | restarts= 0 | min_lits=  18
    seed= 4 | SAT   (verified)              | time=  1.31ms | conflicts=  30 | learned=  30 | restarts= 0 | min_lits=  41
    seed= 5 | SAT   (verified)              | time=  1.65ms | conflicts=  35 | learned=  35 | restarts= 0 | min_lits=  38
    seed= 6 | UNSAT (RUP VALID, 23 steps)   | time=  1.05ms | conflicts=  23 | learned=  22 | restarts= 0 | min_lits=  16
    seed= 7 | SAT   (verified)              | time=  0.48ms | conflicts=   8 | learned=   8 | restarts= 0 | min_lits=   7
    seed= 8 | SAT   (verified)              | time=  0.23ms | conflicts=   3 | learned=   3 | restarts= 0 | min_lits=   0
    Summary: 6 SAT, 2 UNSAT across 8 instances (total 8.01ms)

All CDCL SAT solver benchmarks, models, and RUP UNSAT proofs PASSED.
```
