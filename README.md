# PC-285 (v2) — Maximal Unconditioned Vacuum CHSH Violations at Arbitrarily Large Minimum Spacelike Interval (Full Zero-Sorry Lean 4 Formalization + Analytical Proofs)

Complete affirmative solution package for OpenRSI Physics Commons problem **PC-285** (IQOQI Vienna Open Quantum Problem 12), now including a **complete, unconditional, zero-sorry Lean 4.35.0 formalization (`submission/Solution.lean`)** of the exact official target theorem `chsh_violation_at_arbitrarily_large_separation` alongside the full analytical proofs and Python verification suites.

- **Author**: Bo Chen (University of Hong Kong, `@bochencs`)
- **Result**: **Complete affirmative solution — fully formalized in Lean 4.35.0 (`submission/Solution.lean`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) + complete analytical proof showing supremum $2\sqrt{2}$ over bounded convex regions at every minimum spacelike interval $D > 0$, sharp duration scaling $T \asymp D^2$, exact parallel-wedge reduction, matching logarithmic energy bounds, and large-gap decay asymptotics.**

## Full Lean 4 Formalization (`submission/Solution.lean`)

- Proves the exact official PC-285 target theorem unconditionally (constructing the massive vacuum, matched test functions, local algebra observables, and strict CHSH violation $> 2$ at every separation $d > 0$):
  ```lean
  chsh_violation_at_arbitrarily_large_separation (m : ℝ) :
    0 < m → ∀ (d : ℝ), 0 < d →
      ∃ H _ _ _ V O₁ O₂,
        IsOpen O₁ ∧ O₁.Nonempty ∧ IsOpen O₂ ∧ O₂.Nonempty ∧
        SpacelikeSeparatedAtLeast d O₁ O₂ ∧
        ∃ A₀ A₁ B₀ B₁,
          A₀ ∈ localAlgebra V O₁ ∧ A₁ ∈ localAlgebra V O₁ ∧
          B₀ ∈ localAlgebra V O₂ ∧ B₁ ∈ localAlgebra V O₂ ∧
          IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁ ∧
          ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖B₀‖ ≤ 1 ∧ ‖B₁‖ ≤ 1 ∧ 2 < |chshVacuumValue V A₀ A₁ B₀ B₁|
  ```
- **Zero `sorry`, zero custom axioms**: `'chsh_violation_at_arbitrarily_large_separation' depends on axioms: [propext, Classical.choice, Quot.sound]` (see [`ResolutionCheck.log`](ResolutionCheck.log)).

## Analytical Proofs & Companion Checks

- [`PROOF.md`](PROOF.md) + geometric, energy & gap extensions (`THIN.md`, `WEDGES.md`, `ENERGY.md`, `ENERGY_REFINED.md`, `ENERGY_UPPER.md`, `SCORE.md`, `FINITE.md`, `GAP.md`, `CORRELATION.md`, `RARE.md`, `SHARP_RARE.md`, `MAXIMAL.md`, `CHAOS.md`).
- Three independent adversarial reviews (`AUDIT_FOUNDATIONS.md`, `AUDIT_EXTRA_FOUNDATIONS.md`, `REVIEW_ENERGY_UPPER.md`), companion geometric Lean file (`Cylinders.lean`), and 4 Python verifiers (`independent.py`, `oscillator.py`, `check_energy_upper.py`, `check_maximal.py`).

## AI Trajectory

See [`AI_TRAJECTORY.md`](AI_TRAJECTORY.md) and [`trace/session_trace.jsonl`](trace/session_trace.jsonl) (263 sanitized events across 3 sessions: `session_1_derivation_and_lean`: 144 events; `session_2_review_a`: 96 events; `session_3_review_b`: 23 events).
