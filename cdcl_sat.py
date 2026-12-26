#!/usr/bin/env python3
"""
Pure-Python Conflict-Driven Clause Learning (CDCL) Boolean SAT Solver.

Zero external dependencies (Python 3.12 standard library only).

Implements:
- Two-Watched-Literal (2WL) unit propagation
- Implication graph and 1-UIP conflict analysis
- Recursive MiniSat-style learned clause minimization with abstract level pruning
- Non-chronological backjumping, VSIDS binary max-heap, phase saving, Luby restarts
- RUP (Reverse Unit Propagation) UNSAT proof generation and independent proof checker
- DIMACS CNF parser, serializer, CLI runner, and built-in verification benchmarks
"""

from __future__ import annotations

import argparse
import random
import time
from dataclasses import dataclass
from typing import Iterable, Sequence


class VarOrderHeap:
    """Binary max-heap indexed by variable id for O(log V) VSIDS priority updates."""

    __slots__ = ("activity", "heap", "pos")

    def __init__(self, num_vars: int, activity: list[float]) -> None:
        self.activity = activity
        self.heap: list[int] = list(range(num_vars))
        self.pos: list[int] = list(range(num_vars))

    def __bool__(self) -> bool:
        return bool(self.heap)

    def in_heap(self, v: int) -> bool:
        return self.pos[v] != -1

    def _sift_up(self, i: int) -> None:
        heap = self.heap
        pos = self.pos
        act = self.activity
        v = heap[i]
        v_act = act[v]
        while i > 0:
            parent = (i - 1) >> 1
            pv = heap[parent]
            if v_act <= act[pv]:
                break
            heap[i] = pv
            pos[pv] = i
            i = parent
        heap[i] = v
        pos[v] = i

    def _sift_down(self, i: int) -> None:
        heap = self.heap
        pos = self.pos
        act = self.activity
        n = len(heap)
        v = heap[i]
        v_act = act[v]
        while True:
            left = (i << 1) + 1
            if left >= n:
                break
            right = left + 1
            best = left
            if right < n and act[heap[right]] > act[heap[left]]:
                best = right
            bv = heap[best]
            if v_act >= act[bv]:
                break
            heap[i] = bv
            pos[bv] = i
            i = best
        heap[i] = v
        pos[v] = i

    def insert(self, v: int) -> None:
        if self.pos[v] != -1:
            return
        idx = len(self.heap)
        self.heap.append(v)
        self.pos[v] = idx
        self._sift_up(idx)

    def increase(self, v: int) -> None:
        idx = self.pos[v]
        if idx != -1:
            self._sift_up(idx)

    def pop_max(self) -> int:
        heap = self.heap
        pos = self.pos
        top = heap[0]
        last = heap.pop()
        pos[top] = -1
        if heap:
            heap[0] = last
            pos[last] = 0
            self._sift_down(0)
        return top


def luby(i: int) -> int:
    """Return the i-th element (1-indexed) of the Luby sequence: 1, 1, 2, 1, 1, 2, 4, ..."""
    size = 1
    seq = 0
    while size < i + 1:
        seq += 1
        size = (size << 1) + 1
    while size - 1 != i:
        size = (size - 1) >> 1
        seq -= 1
        i = i % size
    return 1 << seq


@dataclass
class SolveStats:
    decisions: int = 0
    propagations: int = 0
    conflicts: int = 0
    restarts: int = 0
    learned_clauses: int = 0
    minimized_literals: int = 0
    elapsed_ms: float = 0.0


class CDCLSolver:
    """
    Conflict-Driven Clause Learning SAT Solver with RUP UNSAT proof logging.

    External API uses 1-indexed DIMACS signed integers (+v True, -v False).
    Internal literal encoding maps +v -> 2*(v-1), -v -> 2*(v-1)+1.
    """

    def __init__(
        self,
        num_vars: int,
        var_decay: float = 0.95,
        restart_base: int = 100,
        record_proof: bool = True,
    ) -> None:
        self.num_vars = num_vars
        self.var_decay = var_decay
        self.restart_base = restart_base
        self.record_proof = record_proof

        self.clauses: list[list[int]] = []
        self.watches: list[list[int]] = [[] for _ in range(2 * num_vars)]

        self.assign: list[int] = [-1] * num_vars
        self.level: list[int] = [0] * num_vars
        self.reason: list[int] = [-1] * num_vars
        self.phase: list[int] = [0] * num_vars

        self.trail: list[int] = []
        self.trail_lim: list[int] = []
        self.qhead: int = 0

        self.activity: list[float] = [0.0] * num_vars
        self.var_inc: float = 1.0
        self.order = VarOrderHeap(num_vars, self.activity)
        self._seen: bytearray = bytearray(num_vars)

        self.unsat: bool = False
        self.proof: list[list[int]] = []
        self.stats = SolveStats()

    @staticmethod
    def _to_internal(dimacs_lit: int) -> int:
        v = abs(dimacs_lit) - 1
        return (v << 1) | (1 if dimacs_lit < 0 else 0)

    @staticmethod
    def _to_dimacs(lit: int) -> int:
        v = (lit >> 1) + 1
        return -v if (lit & 1) else v

    def _record_empty_clause(self) -> None:
        if self.record_proof and (not self.proof or self.proof[-1] != []):
            self.proof.append([])

    def _lit_val(self, lit: int) -> int:
        a = self.assign[lit >> 1]
        if a == -1:
            return -1
        return a ^ (lit & 1)

    def _decision_level(self) -> int:
        return len(self.trail_lim)

    def _enqueue(self, lit: int, reason_cid: int) -> bool:
        """Assign lit = True. Returns False if conflicting with existing assignment."""
        val = self._lit_val(lit)
        if val != -1:
            return val == 1
        v = lit >> 1
        self.assign[v] = 1 ^ (lit & 1)
        self.level[v] = len(self.trail_lim)
        self.reason[v] = reason_cid
        self.trail.append(lit)
        return True

    def _attach_clause(self, clause: list[int]) -> int:
        cid = len(self.clauses)
        self.clauses.append(clause)
        self.watches[clause[0] ^ 1].append(cid)
        self.watches[clause[1] ^ 1].append(cid)
        return cid

    def add_clause(self, dimacs_lits: Iterable[int]) -> None:
        """Add a clause using 1-indexed signed DIMACS literals."""
        if self.unsat:
            return
        seen_lits: set[int] = set()
        cleaned: list[int] = []
        for dl in dimacs_lits:
            if dl == 0:
                continue
            lit = self._to_internal(dl)
            if (lit ^ 1) in seen_lits:
                return
            if lit in seen_lits:
                continue
            val = self._lit_val(lit)
            if val == 1:
                return
            if val == 0:
                continue
            seen_lits.add(lit)
            cleaned.append(lit)

        if not cleaned:
            self.unsat = True
            self._record_empty_clause()
            return
        if len(cleaned) == 1:
            if not self._enqueue(cleaned[0], -1):
                self.unsat = True
                self._record_empty_clause()
            return
        for lit in cleaned:
            self._bump_var_activity(lit >> 1, 0.1)
        self._attach_clause(cleaned)

    def add_clauses(self, clauses: Iterable[Iterable[int]]) -> None:
        for c in clauses:
            self.add_clause(c)

    def _bump_var_activity(self, v: int, mult: float = 1.0) -> None:
        self.activity[v] += self.var_inc * mult
        if self.activity[v] > 1e100:
            act = self.activity
            for i in range(self.num_vars):
                act[i] *= 1e-100
            self.var_inc *= 1e-100
        self.order.increase(v)

    def _decay_var_activity(self) -> None:
        self.var_inc /= self.var_decay

    def _propagate(self) -> int:
        """Run BCP using two-watched literals. Returns conflicting clause id or -1."""
        assign = self.assign
        clauses = self.clauses
        watches = self.watches
        trail = self.trail
        level = self.level
        reason = self.reason
        cur_lvl = len(self.trail_lim)
        props = 0

        while self.qhead < len(trail):
            p = trail[self.qhead]
            self.qhead += 1
            props += 1
            false_lit = p ^ 1
            ws = watches[p]
            n_ws = len(ws)
            i = 0
            j = 0
            while i < n_ws:
                cid = ws[i]
                i += 1
                c = clauses[cid]
                if c[0] == false_lit:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                fa = assign[first >> 1]
                if fa != -1 and (fa ^ (first & 1)) == 1:
                    ws[j] = cid
                    j += 1
                    continue

                found = False
                for k in range(2, len(c)):
                    lit = c[k]
                    la = assign[lit >> 1]
                    if la == -1 or (la ^ (lit & 1)) == 1:
                        c[1], c[k] = lit, false_lit
                        watches[lit ^ 1].append(cid)
                        found = True
                        break
                if found:
                    continue

                ws[j] = cid
                j += 1
                if fa != -1:
                    while i < n_ws:
                        ws[j] = ws[i]
                        i += 1
                        j += 1
                    del ws[j:]
                    self.qhead = len(trail)
                    self.stats.propagations += props
                    return cid
                else:
                    fv = first >> 1
                    assign[fv] = 1 ^ (first & 1)
                    level[fv] = cur_lvl
                    reason[fv] = cid
                    trail.append(first)
            del ws[j:]

        self.stats.propagations += props
        return -1

    def _analyze(self, confl_cid: int) -> tuple[list[int], int]:
        """Compute 1-UIP learned clause and non-chronological backtrack level."""
        seen = self._seen
        level = self.level
        reason = self.reason
        clauses = self.clauses
        trail = self.trail
        cur_lvl = len(self.trail_lim)

        learnt: list[int] = [-1]
        to_clear: list[int] = []
        path_c = 0
        p = -1
        idx = len(trail) - 1
        c = clauses[confl_cid]

        while True:
            start = 0 if p == -1 else 1
            for k in range(start, len(c)):
                lit = c[k]
                v = lit >> 1
                if not seen[v] and level[v] > 0:
                    self._bump_var_activity(v)
                    seen[v] = 1
                    to_clear.append(v)
                    if level[v] == cur_lvl:
                        path_c += 1
                    else:
                        learnt.append(lit)

            while not seen[trail[idx] >> 1]:
                idx -= 1
            p = trail[idx]
            idx -= 1
            pv = p >> 1
            seen[pv] = 0
            path_c -= 1
            if path_c == 0:
                break
            c = clauses[reason[pv]]

        learnt[0] = p ^ 1

        abstract_levels = 0
        for k in range(1, len(learnt)):
            abstract_levels |= 1 << (level[learnt[k] >> 1] & 63)

        orig_len = len(learnt)
        out_j = 1
        for k in range(1, len(learnt)):
            lit = learnt[k]
            if reason[lit >> 1] == -1 or not self._lit_redundant(
                lit, abstract_levels, to_clear
            ):
                learnt[out_j] = lit
                out_j += 1
        del learnt[out_j:]
        self.stats.minimized_literals += orig_len - len(learnt)

        for v in to_clear:
            seen[v] = 0

        if len(learnt) == 1:
            bt_level = 0
        else:
            max_i = 1
            max_lvl = level[learnt[1] >> 1]
            for k in range(2, len(learnt)):
                lv = level[learnt[k] >> 1]
                if lv > max_lvl:
                    max_lvl = lv
                    max_i = k
            learnt[1], learnt[max_i] = learnt[max_i], learnt[1]
            bt_level = max_lvl

        return learnt, bt_level

    def _lit_redundant(
        self, lit: int, abstract_levels: int, to_clear: list[int]
    ) -> bool:
        """Check whether `lit` is recursively implied by other literals in `seen` / level 0."""
        seen = self._seen
        level = self.level
        reason = self.reason
        clauses = self.clauses

        stack: list[int] = [lit]
        top_before = len(to_clear)

        while stack:
            cur = stack.pop()
            r_cid = reason[cur >> 1]
            c = clauses[r_cid]
            for k in range(1, len(c)):
                q = c[k]
                qv = q >> 1
                if not seen[qv] and level[qv] > 0:
                    if reason[qv] != -1 and (
                        abstract_levels & (1 << (level[qv] & 63))
                    ):
                        seen[qv] = 1
                        to_clear.append(qv)
                        stack.append(q)
                    else:
                        for idx in range(top_before, len(to_clear)):
                            seen[to_clear[idx]] = 0
                        del to_clear[top_before:]
                        return False
        return True

    def _cancel_until(self, target_level: int) -> None:
        if len(self.trail_lim) <= target_level:
            return
        assign = self.assign
        phase = self.phase
        reason = self.reason
        trail = self.trail
        order = self.order
        cutoff = self.trail_lim[target_level]
        for i in range(len(trail) - 1, cutoff - 1, -1):
            lit = trail[i]
            v = lit >> 1
            phase[v] = assign[v]
            assign[v] = -1
            reason[v] = -1
            order.insert(v)
        del trail[cutoff:]
        del self.trail_lim[target_level:]
        self.qhead = cutoff

    def _pick_branch_lit(self) -> int:
        """Pick unassigned variable with highest VSIDS activity, using saved phase."""
        assign = self.assign
        order = self.order
        while order:
            v = order.pop_max()
            if assign[v] == -1:
                return (v << 1) | (1 - self.phase[v])
        return -1

    def solve(self) -> list[bool] | None:
        """
        Solve the CNF instance.

        Returns:
            A 1-indexed boolean assignment list `model` of length `num_vars + 1`
            (where `model[v]` is the truth value of variable `v`) if SAT,
            or `None` if UNSAT.
        """
        t0 = time.perf_counter()
        if self.unsat:
            self._record_empty_clause()
            self.stats.elapsed_ms = (time.perf_counter() - t0) * 1000.0
            return None

        restart_idx = 1
        conflicts_until_restart = luby(restart_idx) * self.restart_base
        conflicts_since_restart = 0

        while True:
            confl = self._propagate()
            if confl != -1:
                self.stats.conflicts += 1
                conflicts_since_restart += 1
                if self._decision_level() == 0:
                    self.unsat = True
                    self._record_empty_clause()
                    self.stats.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                    return None

                learnt, bt_level = self._analyze(confl)
                if self.record_proof:
                    self.proof.append([self._to_dimacs(lit) for lit in learnt])
                self._cancel_until(bt_level)
                if len(learnt) == 1:
                    self._enqueue(learnt[0], -1)
                else:
                    cid = self._attach_clause(learnt)
                    self._enqueue(learnt[0], cid)
                self.stats.learned_clauses += 1
                self._decay_var_activity()
            else:
                if conflicts_since_restart >= conflicts_until_restart:
                    self._cancel_until(0)
                    self.stats.restarts += 1
                    restart_idx += 1
                    conflicts_until_restart = luby(restart_idx) * self.restart_base
                    conflicts_since_restart = 0
                    continue

                branch_lit = self._pick_branch_lit()
                if branch_lit == -1:
                    self.stats.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                    model = [False] + [a == 1 for a in self.assign]
                    return model

                self.stats.decisions += 1
                self.trail_lim.append(len(self.trail))
                self._enqueue(branch_lit, -1)


def parse_dimacs(text: str) -> tuple[int, list[list[int]]]:
    """Parse a DIMACS CNF string into `(num_vars, clauses)`."""
    num_vars = 0
    clauses: list[list[int]] = []
    current: list[int] = []
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("c") or line.startswith("%"):
            continue
        if line.startswith("p"):
            parts = line.split()
            if len(parts) < 4 or parts[1] != "cnf":
                raise ValueError(f"Invalid DIMACS header: {line}")
            num_vars = int(parts[2])
            continue
        for tok in line.split():
            lit = int(tok)
            if lit == 0:
                if current:
                    clauses.append(current)
                    current = []
            else:
                num_vars = max(num_vars, abs(lit))
                current.append(lit)
    if current:
        clauses.append(current)
    return num_vars, clauses


def to_dimacs(num_vars: int, clauses: Sequence[Sequence[int]]) -> str:
    lines = [f"p cnf {num_vars} {len(clauses)}"]
    for c in clauses:
        lines.append(" ".join(str(l) for l in c) + " 0")
    return "\n".join(lines)


def verify_model(clauses: Sequence[Sequence[int]], model: Sequence[bool]) -> bool:
    """Independently verify that `model` satisfies every single clause."""
    for c in clauses:
        sat = False
        for lit in c:
            val = model[abs(lit)]
            if (lit > 0 and val) or (lit < 0 and not val):
                sat = True
                break
        if not sat:
            return False
    return True


def format_rup_proof(proof: Sequence[Sequence[int]]) -> str:
    """Format a RUP UNSAT proof as 0-terminated DIMACS clause lines."""
    lines = [
        (" ".join(str(lit) for lit in clause) + " 0") if clause else "0"
        for clause in proof
    ]
    return "\n".join(lines)


def verify_rup_proof(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    proof: Sequence[Sequence[int]],
) -> bool:
    """
    Independently verify a RUP (Reverse Unit Propagation) UNSAT proof.

    Each clause C in `proof` must trigger a unit-propagation conflict when every
    literal in C is assumed False under the original clauses plus prior proof
    clauses. Returns True iff every step is valid and the empty clause is derived.
    """
    if not proof:
        return False

    max_var = num_vars
    for c in clauses:
        for dl in c:
            if dl != 0 and abs(dl) > max_var:
                max_var = abs(dl)
    for c in proof:
        for dl in c:
            if dl != 0 and abs(dl) > max_var:
                max_var = abs(dl)

    assign: list[int] = [-1] * max_var
    watches: list[list[int]] = [[] for _ in range(2 * max_var)]
    db: list[list[int]] = []
    trail: list[int] = []
    qhead = 0
    base_conflict = False

    def to_internal(dl: int) -> int:
        v = abs(dl) - 1
        return (v << 1) | (1 if dl < 0 else 0)

    def propagate() -> bool:
        nonlocal qhead
        while qhead < len(trail):
            p = trail[qhead]
            qhead += 1
            false_lit = p ^ 1
            ws = watches[false_lit]
            n_ws = len(ws)
            i = 0
            j = 0
            while i < n_ws:
                cid = ws[i]
                i += 1
                c = db[cid]
                if c[0] == false_lit:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                fa = assign[first >> 1]
                if fa != -1 and (fa ^ (first & 1)) == 1:
                    ws[j] = cid
                    j += 1
                    continue

                found = False
                for k in range(2, len(c)):
                    lit = c[k]
                    la = assign[lit >> 1]
                    if la == -1 or (la ^ (lit & 1)) == 1:
                        c[1], c[k] = lit, false_lit
                        watches[lit].append(cid)
                        found = True
                        break
                if found:
                    continue

                ws[j] = cid
                j += 1
                if fa != -1:
                    while i < n_ws:
                        ws[j] = ws[i]
                        i += 1
                        j += 1
                    del ws[j:]
                    qhead = len(trail)
                    return True
                fv = first >> 1
                assign[fv] = 1 ^ (first & 1)
                trail.append(first)
            del ws[j:]
        return False

    def add_base_clause(raw_lits: Sequence[int]) -> None:
        nonlocal base_conflict
        if base_conflict:
            return
        seen: set[int] = set()
        cleaned: list[int] = []
        for dl in raw_lits:
            if dl == 0:
                continue
            lit = to_internal(dl)
            if (lit ^ 1) in seen:
                return
            if lit in seen:
                continue
            a = assign[lit >> 1]
            if a != -1:
                if (a ^ (lit & 1)) == 1:
                    return
                continue
            seen.add(lit)
            cleaned.append(lit)

        if not cleaned:
            base_conflict = True
            return
        if len(cleaned) == 1:
            u = cleaned[0]
            a = assign[u >> 1]
            if a != -1:
                if (a ^ (u & 1)) == 0:
                    base_conflict = True
                return
            assign[u >> 1] = 1 ^ (u & 1)
            trail.append(u)
            if propagate():
                base_conflict = True
            return

        cid = len(db)
        db.append(cleaned)
        watches[cleaned[0]].append(cid)
        watches[cleaned[1]].append(cid)

    for c in clauses:
        add_base_clause(c)

    for step in proof:
        step_nonzero = [dl for dl in step if dl != 0]
        if base_conflict:
            if not step_nonzero:
                return True
            continue

        seen_step: set[int] = set()
        step_lits: list[int] = []
        tautology = False
        for dl in step_nonzero:
            lit = to_internal(dl)
            if (lit ^ 1) in seen_step:
                tautology = True
                break
            if lit not in seen_step:
                seen_step.add(lit)
                step_lits.append(lit)

        if tautology:
            continue
        if not step_lits:
            return False

        saved_trail = len(trail)
        conflict = False
        for lit in step_lits:
            neg = lit ^ 1
            nv = neg >> 1
            a = assign[nv]
            if a != -1:
                if (a ^ (neg & 1)) == 0:
                    conflict = True
                    break
            else:
                assign[nv] = 1 ^ (neg & 1)
                trail.append(neg)

        if not conflict:
            conflict = propagate()

        for i in range(len(trail) - 1, saved_trail - 1, -1):
            assign[trail[i] >> 1] = -1
        del trail[saved_trail:]
        qhead = saved_trail

        if not conflict:
            return False

        add_base_clause(step_nonzero)

    return False


def _at_most_one_pairwise(lits: Sequence[int]) -> list[list[int]]:
    res: list[list[int]] = []
    n = len(lits)
    for i in range(n):
        for j in range(i + 1, n):
            res.append([-lits[i], -lits[j]])
    return res


def encode_sudoku(grid: Sequence[Sequence[int]]) -> tuple[int, list[list[int]]]:
    """Encode a 9x9 Sudoku puzzle into CNF (729 variables)."""
    def var(r: int, c: int, d: int) -> int:
        return r * 81 + c * 9 + d

    clauses: list[list[int]] = []
    for r in range(9):
        for c in range(9):
            lits = [var(r, c, d) for d in range(1, 10)]
            clauses.append(lits)
            clauses.extend(_at_most_one_pairwise(lits))
    for r in range(9):
        for d in range(1, 10):
            lits = [var(r, c, d) for c in range(9)]
            clauses.append(lits)
            clauses.extend(_at_most_one_pairwise(lits))
    for c in range(9):
        for d in range(1, 10):
            lits = [var(r, c, d) for r in range(9)]
            clauses.append(lits)
            clauses.extend(_at_most_one_pairwise(lits))
    for br in range(0, 9, 3):
        for bc in range(0, 9, 3):
            for d in range(1, 10):
                lits = [
                    var(br + dr, bc + dc, d)
                    for dr in range(3)
                    for dc in range(3)
                ]
                clauses.append(lits)
                clauses.extend(_at_most_one_pairwise(lits))
    for r in range(9):
        for c in range(9):
            if grid[r][c] != 0:
                clauses.append([var(r, c, grid[r][c])])
    return 729, clauses


def decode_and_verify_sudoku(
    puzzle: Sequence[Sequence[int]], model: Sequence[bool]
) -> list[list[int]]:
    sol = [[0] * 9 for _ in range(9)]
    for r in range(9):
        for c in range(9):
            found = [d for d in range(1, 10) if model[r * 81 + c * 9 + d]]
            assert len(found) == 1, f"Cell ({r},{c}) has digits {found}"
            sol[r][c] = found[0]
            if puzzle[r][c] != 0:
                assert sol[r][c] == puzzle[r][c], "Clue mismatch"
    target = set(range(1, 10))
    for i in range(9):
        assert set(sol[i]) == target, f"Row {i} invalid"
        assert {sol[r][i] for r in range(9)} == target, f"Col {i} invalid"
    for br in range(0, 9, 3):
        for bc in range(0, 9, 3):
            box = {sol[br + dr][bc + dc] for dr in range(3) for dc in range(3)}
            assert box == target, f"Box ({br},{bc}) invalid"
    return sol


def encode_n_queens(n: int) -> tuple[int, list[list[int]]]:
    """Encode N-Queens into CNF (N^2 variables)."""
    def var(r: int, c: int) -> int:
        return r * n + c + 1

    clauses: list[list[int]] = []
    for r in range(n):
        row_lits = [var(r, c) for c in range(n)]
        clauses.append(row_lits)
        clauses.extend(_at_most_one_pairwise(row_lits))
    for c in range(n):
        col_lits = [var(r, c) for r in range(n)]
        clauses.append(col_lits)
        clauses.extend(_at_most_one_pairwise(col_lits))
    for d in range(-(n - 1), n):
        diag = [var(r, r - d) for r in range(n) if 0 <= r - d < n]
        if len(diag) > 1:
            clauses.extend(_at_most_one_pairwise(diag))
    for s in range(2 * n - 1):
        anti = [var(r, s - r) for r in range(n) if 0 <= s - r < n]
        if len(anti) > 1:
            clauses.extend(_at_most_one_pairwise(anti))
    return n * n, clauses


def decode_and_verify_n_queens(n: int, model: Sequence[bool]) -> list[int]:
    cols: list[int] = []
    for r in range(n):
        q = [c for c in range(n) if model[r * n + c + 1]]
        assert len(q) == 1, f"Row {r} has queens at {q}"
        cols.append(q[0])
    assert len(set(cols)) == n, "Column collision"
    assert len({r - c for r, c in enumerate(cols)}) == n, "Main diagonal collision"
    assert len({r + c for r, c in enumerate(cols)}) == n, "Anti-diagonal collision"
    return cols


def encode_graph_k_coloring(
    num_nodes: int, edges: Sequence[tuple[int, int]], k: int = 3
) -> tuple[int, list[list[int]]]:
    """Encode Graph k-Coloring into CNF (num_nodes * k variables)."""
    def var(u: int, color: int) -> int:
        return u * k + color + 1

    clauses: list[list[int]] = []
    for u in range(num_nodes):
        lits = [var(u, c) for c in range(k)]
        clauses.append(lits)
        clauses.extend(_at_most_one_pairwise(lits))
    for u, v in edges:
        for c in range(k):
            clauses.append([-var(u, c), -var(v, c)])
    return num_nodes * k, clauses


def decode_and_verify_coloring(
    num_nodes: int, edges: Sequence[tuple[int, int]], k: int, model: Sequence[bool]
) -> list[int]:
    colors: list[int] = []
    for u in range(num_nodes):
        cs = [c for c in range(k) if model[u * k + c + 1]]
        assert len(cs) == 1, f"Node {u} has colors {cs}"
        colors.append(cs[0])
    for u, v in edges:
        assert colors[u] != colors[v], f"Edge ({u},{v}) shares color {colors[u]}"
    return colors


def encode_pigeonhole(pigeons: int, holes: int) -> tuple[int, list[list[int]]]:
    """Encode PHP(pigeons, holes): place `pigeons` into `holes` (UNSAT when pigeons > holes)."""
    def var(p: int, h: int) -> int:
        return p * holes + h + 1

    clauses: list[list[int]] = []
    for p in range(pigeons):
        clauses.append([var(p, h) for h in range(holes)])
    for h in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                clauses.append([-var(p1, h), -var(p2, h)])
    return pigeons * holes, clauses


def generate_random_3sat(
    num_vars: int, ratio: float = 4.26, seed: int = 0
) -> tuple[int, list[list[int]]]:
    """Generate a uniform random 3-SAT instance near the phase transition."""
    rng = random.Random(seed)
    num_clauses = round(num_vars * ratio)
    vars_pool = list(range(1, num_vars + 1))
    clauses: list[list[int]] = []
    for _ in range(num_clauses):
        chosen = rng.sample(vars_pool, 3)
        clauses.append([v if rng.random() < 0.5 else -v for v in chosen])
    return num_vars, clauses


def run_benchmarks() -> None:
    print("CDCL Boolean SAT Solver - Verification & Benchmark Suite")

    hard_sudoku = [
        [8, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 3, 6, 0, 0, 0, 0, 0],
        [0, 7, 0, 0, 9, 0, 2, 0, 0],
        [0, 5, 0, 0, 0, 7, 0, 0, 0],
        [0, 0, 0, 0, 4, 5, 7, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 3, 0],
        [0, 0, 1, 0, 0, 0, 0, 6, 8],
        [0, 0, 8, 5, 0, 0, 0, 1, 0],
        [0, 9, 0, 0, 0, 0, 4, 0, 0],
    ]
    nv, clauses = encode_sudoku(hard_sudoku)
    dimacs_str = to_dimacs(nv, clauses)
    nv_parsed, clauses_parsed = parse_dimacs(dimacs_str)
    assert nv_parsed == nv and len(clauses_parsed) == len(clauses)

    solver = CDCLSolver(nv_parsed)
    solver.add_clauses(clauses_parsed)
    model = solver.solve()
    assert model is not None, "Sudoku should be SAT"
    assert verify_model(clauses_parsed, model), "CNF verification failed on Sudoku"
    sol_grid = decode_and_verify_sudoku(hard_sudoku, model)
    s = solver.stats
    print(
        f"\n[1] Hard 9x9 Sudoku (DIMACS round-trip: {nv} vars, {len(clauses)} clauses)\n"
        f"    Result: SAT (verified) | time={s.elapsed_ms:.2f}ms | "
        f"decisions={s.decisions} | conflicts={s.conflicts} | "
        f"props={s.propagations} | min_lits={s.minimized_literals}"
    )
    for r, row in enumerate(sol_grid):
        line = " ".join(
            f"{d}" + (" |" if c in (2, 5) else "") for c, d in enumerate(row)
        )
        print(f"      {line}")
        if r in (2, 5):
            print("      ------+-------+------")

    nv, clauses = encode_n_queens(12)
    solver = CDCLSolver(nv)
    solver.add_clauses(clauses)
    model = solver.solve()
    assert model is not None, "12-Queens should be SAT"
    assert verify_model(clauses, model), "CNF verification failed on 12-Queens"
    queens = decode_and_verify_n_queens(12, model)
    s = solver.stats
    print(
        f"\n[2] 12-Queens ({nv} vars, {len(clauses)} clauses)\n"
        f"    Result: SAT (verified) | time={s.elapsed_ms:.2f}ms | "
        f"decisions={s.decisions} | conflicts={s.conflicts} | props={s.propagations}\n"
        f"    Columns by row: {queens}"
    )

    petersen_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    nv, clauses = encode_graph_k_coloring(10, petersen_edges, k=3)
    solver = CDCLSolver(nv)
    solver.add_clauses(clauses)
    model = solver.solve()
    assert model is not None, "Petersen graph is 3-colorable"
    assert verify_model(clauses, model)
    colors = decode_and_verify_coloring(10, petersen_edges, 3, model)
    s = solver.stats
    print(
        f"\n[3] Graph 3-Coloring - Petersen Graph ({nv} vars, {len(clauses)} clauses)\n"
        f"    Result: SAT (verified) | time={s.elapsed_ms:.2f}ms | "
        f"decisions={s.decisions} | conflicts={s.conflicts}\n"
        f"    Node colors (0..9): {colors}"
    )

    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    nv_k4, cl_k4 = encode_graph_k_coloring(4, k4_edges, k=3)
    s_k4 = CDCLSolver(nv_k4, record_proof=True)
    s_k4.add_clauses(cl_k4)
    assert s_k4.solve() is None, "K4 is NOT 3-colorable"
    assert verify_rup_proof(nv_k4, cl_k4, s_k4.proof), "Invalid RUP proof on K4"
    print(
        f"    K4 3-Coloring check: UNSAT (RUP proof VALID, {len(s_k4.proof)} steps) | "
        f"time={s_k4.stats.elapsed_ms:.2f}ms | conflicts={s_k4.stats.conflicts}"
    )

    nv, clauses = encode_pigeonhole(6, 5)
    solver = CDCLSolver(nv, record_proof=True)
    solver.add_clauses(clauses)
    model = solver.solve()
    assert model is None, "PHP-5 must be UNSAT"
    assert verify_rup_proof(nv, clauses, solver.proof), "Invalid RUP proof on PHP-5"
    s = solver.stats
    print(
        f"\n[4] Pigeonhole Principle PHP-5 (6 pigeons, 5 holes | {nv} vars, {len(clauses)} clauses)\n"
        f"    Result: UNSAT (RUP proof VALID, {len(solver.proof)} steps) | time={s.elapsed_ms:.2f}ms | "
        f"decisions={s.decisions} | conflicts={s.conflicts} | "
        f"restarts={s.restarts} | learned={s.learned_clauses} | min_lits={s.minimized_literals}"
    )

    print("\n[5] Random 3-SAT at Phase Transition (50 vars, 213 clauses, ratio=4.26)")
    sat_count = 0
    unsat_count = 0
    total_ms = 0.0
    for seed in range(1, 9):
        nv, clauses = generate_random_3sat(50, ratio=4.26, seed=seed)
        solver = CDCLSolver(nv, record_proof=True)
        solver.add_clauses(clauses)
        model = solver.solve()
        s = solver.stats
        total_ms += s.elapsed_ms
        if model is not None:
            assert verify_model(clauses, model), f"Invalid model on seed={seed}"
            sat_count += 1
            tag = "SAT   (verified)"
        else:
            assert verify_rup_proof(nv, clauses, solver.proof), (
                f"Invalid RUP proof on seed={seed}"
            )
            unsat_count += 1
            tag = f"UNSAT (RUP VALID, {len(solver.proof)} steps)"
        print(
            f"    seed={seed:2d} | {tag:<29} | time={s.elapsed_ms:6.2f}ms | "
            f"conflicts={s.conflicts:4d} | learned={s.learned_clauses:4d} | "
            f"restarts={s.restarts:2d} | min_lits={s.minimized_literals:4d}"
        )
    print(
        f"    Summary: {sat_count} SAT, {unsat_count} UNSAT across 8 instances "
        f"(total {total_ms:.2f}ms)"
    )
    assert sat_count > 0 and unsat_count > 0, (
        "Expected both SAT and UNSAT instances near the 4.26 phase transition"
    )

    print("\nAll CDCL SAT solver benchmarks, models, and RUP UNSAT proofs PASSED.")


def run_cli_file(cnf_path: str, proof_target: str | None) -> None:
    with open(cnf_path, "r", encoding="utf-8") as fh:
        num_vars, clauses = parse_dimacs(fh.read())

    solver = CDCLSolver(num_vars, record_proof=True)
    solver.add_clauses(clauses)
    model = solver.solve()
    s = solver.stats

    if model is not None:
        assert verify_model(clauses, model), "Generated model failed verification"
        print(
            f"SAT (verified) | vars={num_vars} | clauses={len(clauses)} | "
            f"time={s.elapsed_ms:.2f}ms | decisions={s.decisions} | "
            f"conflicts={s.conflicts} | props={s.propagations}"
        )
        lits = " ".join(str(v if model[v] else -v) for v in range(1, num_vars + 1))
        print(f"v {lits} 0")
    else:
        assert verify_rup_proof(num_vars, clauses, solver.proof), (
            "Generated RUP UNSAT proof failed verification"
        )
        print(
            f"UNSAT (RUP proof VALID, {len(solver.proof)} steps) | "
            f"vars={num_vars} | clauses={len(clauses)} | "
            f"time={s.elapsed_ms:.2f}ms | decisions={s.decisions} | "
            f"conflicts={s.conflicts} | learned={s.learned_clauses}"
        )
        if proof_target is not None:
            proof_text = format_rup_proof(solver.proof)
            if proof_target == "-":
                print(proof_text)
            else:
                with open(proof_target, "w", encoding="utf-8") as out:
                    out.write(proof_text + "\n")
                print(f"Wrote RUP proof to {proof_target}")


def main(argv: Sequence[str] | None = None) -> None:
    parser = argparse.ArgumentParser(
        description="Pure-Python CDCL Boolean SAT Solver with RUP UNSAT proof verification."
    )
    parser.add_argument(
        "--cnf",
        metavar="PATH",
        help="Path to a DIMACS CNF file to solve (runs built-in benchmarks if omitted).",
    )
    parser.add_argument(
        "--proof",
        nargs="?",
        const="-",
        default=None,
        metavar="PATH",
        help="Emit verified RUP UNSAT proof (stdout if no path given, or write to PATH).",
    )
    args = parser.parse_args(argv)
    if args.cnf is not None:
        run_cli_file(args.cnf, args.proof)
    else:
        run_benchmarks()


if __name__ == "__main__":
    main()
