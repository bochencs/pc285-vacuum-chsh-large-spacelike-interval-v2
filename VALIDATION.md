# What was checked

The positive conclusion in the [Commons task](https://openrsi.foundation/openrsi-physics/#commons/p/PC-285) requires two nonempty open sets for every positive mass and requested positive interval, a cyclic free vacuum, and four local self-adjoint contractions in its double-commutant algebras. The spacelike condition is imposed on every cross pair of **points** of the specified opens. The benchmark uses the real part of the CHSH functional. By commutation the four cross terms here are real. Measurement bias, auxiliary trials and conditional outcomes do not enter the argument.

## Formal part

The tested Lean release was 4.35.0 with mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679.

1. [Cylinders.lean](Cylinders.lean) gives ten lemmas on $\mathbb R\times\mathbb R^3$ including the open-set, nonemptiness, strict separation, interval, nesting and transfer arguments. The elementary growth inequality is checked too. [Standalone log](geometry.log).
2. [Field.inc](Field.inc) uses the **actual** local-algebra and CHSH definitions to prove monotonicity of both generated and local von Neumann algebras, transfer of the four contractions, and the conditional implication with the official positive target as conclusion. [Run log](field.log). The premise is existence at each positive mass of a cyclic representation with the finite tube property and a violation for some small separated cone pair. These are the field-theory facts in [the proof](PROOF.md), with an alternative route to the second input via [the oscillator argument](ENERGY_UPPER.md) and [localization](FINITE.md). They remain assumptions of the Lean implication. All fourteen printed dependency lists contain only the standard three axioms.
3. [bridge.py](bridge.py) reads a local copy of the PC-000285 statement from [the original dataset](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks) at revision dae5be249ad02623ba54ac2201d97532e498ae38, checks its SHA-256, and uses lines 27–109 for definitions and the positive target type starting on line 117. It does not import the problem's placeholders. The dataset file is not redistributed here. Running the optional bridge requires independent dataset access.

This is a partial formalization. The files do not purport to pass the full theorem checker as Solution.lean.

## Reproduction

Use Python 3.12 with NumPy, SciPy and SymPy. Set MATHLIB_ROOT to the path of the configured mathlib checkout. The archive contains REPLAY.sh for integrity and local calculations. Set PC285_STATEMENT to the path of the official Challenge.lean to include the additional conditional binding check. Direct invocations are

~~~bash
python3 -B -W error independent.py
python3 -B -W error oscillator.py
python3 -B -W error check_energy_upper.py
python3 -B -W error check_maximal.py
here="$(pwd)"
(cd "$MATHLIB_ROOT" && lake env lean "$here/Cylinders.lean")
python3 -B -W error bridge.py "$PC285_STATEMENT" "$MATHLIB_ROOT"
~~~

The [basic checks](independent.log) include 4,096 exact cylinder identities, 8,748 accelerated-path cases, 3,528 modular projection blocks, 1,800 CHSH decompositions and a Fourier test. [The exact score checks](oscillator.log) use 36 width and squeezing choices, comparing frequency-space quadrature with the autocorrelation integral. [A separate implementation](CHECK_ENERGY_UPPER.log) checks the rational identities and asymptotics. [The full covariance check](check_maximal.log) uses a basis of the 15-dimensional Hermitian quotient by constants in local dimension four. These finite tests check calculations in the proofs. The continuum conclusions rest on the arguments in the accompanying notes.
