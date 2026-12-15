[![](logo.svg)](https://axiommath.ai/)

# Correspondence between open KPZ equation and JT gravity

This is a Lean 4 formalization of the main results of
[Correspondence between open KPZ equation and JT gravity](https://arxiv.org/abs/2612.22774)
by Promit Ghosal, Chihiro Matsui, Masataka Watanabe, Zongrui Yang, and Zhengye Zhou.

The Lean formalization was developed at Axiom Math by Guillaume Remy using AxiomProver.

## Main Results

Theorem 12.1 connects the stationary open KPZ equation on an interval with JT gravity:

* **Boundary amplitudes.** For all real boundary parameters, joint exponential moments of KPZ height
  increments equal ratios of regularized JT boundary amplitudes.
* **Exact formulas.** The Askey–Wilson contour formula for the open ASEP particle system yields the
  Barnes integral formula for stationary open KPZ in the scaling limit.
* **Transfer operator.** Under rescaling, the open ASEP transfer operator gives rise to the JT
  Hamiltonian, and its boundary vectors converge to brane wavefunctions.
* **Random geometry.** The gap between the two Brownian paths describing stationary KPZ defines a random
  reparametrization of the interval. Under a specific weighting, its length has an explicit density.
* **Interval versus circle.** The interval law differs from the circle Schwarzian measure. The paper
  shows how to recover the latter starting from the gap conditioned to return to zero.

## Formal Challenge

[Challenge/KPZJTChallenge.lean](Challenge/KPZJTChallenge.lean) states the eight individual headline
theorems — `KPZJT.assemblyContinuum`, `KPZJT.assemblyFiniteContours`, `KPZJT.assemblyTransfer`,
`KPZJT.assemblyInterval`, `KPZJT.assemblyCircle`, `KPZJT.amplitude`, `KPZJT.barnesContour`, and
`KPZJT.variational` — together with their combined conjunction `KPZJT.paperFull`, with `sorry` as proof.
The definitions and claims they use are in [KPZJT/Statements.lean](KPZJT/Statements.lean) and its
imports (`KPZJT/Defs/*.lean` and `KPZJT/Claims/*.lean`).

[Solution/KPZJTSolution.lean](Solution/KPZJTSolution.lean) proves all nine Challenge statements
unconditionally from the `KPZJT` library (`KPZJT/Proofs/*.lean`) with zero `sorry`.
The formal proof uses only Lean's three standard axioms: `propext`, `Quot.sound`, and `Classical.choice`.

This project builds on Lean `v4.36.0` with pinned Lake dependencies (see [lakefile.toml](lakefile.toml),
[lake-manifest.json](lake-manifest.json), and [NOTICE](NOTICE)).

To build:

```sh
lake exe cache get
lake build
```

To verify with Lean's built-in comparator (`lake comparator`, merged into core Lean/Lake as of `v4.35.0`;
requires `bubblewrap` / `bwrap` on Linux for sandboxed execution):

```sh
lake comparator --config comparator.json
```

The comparator checks that all nine statements in `KPZJTSolution` match `KPZJTChallenge`, use only
`propext`, `Quot.sound`, and `Classical.choice`, and pass a full replay of the exported environment in
Lean's kernel. With pre-cached dependencies on a 32-vCPU Linux machine (`m7i.8xlarge`, `bubblewrap`
0.9.0), sandboxed `lake comparator --config comparator.json` completes in ~5.5 minutes (5m 32s wall
time, peak process-tree RSS ~4.2 GiB) and reports `Lean default kernel accepts the solution` /
`Your solution is okay!`. Locally on a 16-core machine (with pre-cached dependencies), `lake build`
completes in ~12 minutes (peak RAM ~4.7 GB).
