module

public import KPZJT.Statements

/-!
# The formal challenge

Formal statements of the main results of *Correspondence between open KPZ equation and JT gravity*
(Promit Ghosal, Chihiro Matsui, Masataka Watanabe, Zongrui Yang, and Zhengye Zhou,
`arXiv:2612.22774`), with `sorry` as proof. The definitions and claims they use are in
`KPZJT.Statements` and its imports (`KPZJT.Defs.*` and `KPZJT.Claims.*`). The module
`KPZJTSolution` proves the same statements without `sorry`.
-/

set_option autoImplicit false
set_option warningAsError false

@[expose] public section

namespace KPZJT

/-- **Theorem 12.1(1)** (continuum correspondence: Robin SHE stationarity, entire Brownian
numerators, regularized Liouville amplitudes, and regularized Barnes integrals).

For all real boundary parameters `u, v`, the stationary open KPZ law exists and its
multipoint exponential transform equals the ratio of entire Brownian numerators, of
regularized Liouville amplitudes, and of regularized Barnes integrals; for `u + v > 0`
it is also the ratio of ordinary absolutely convergent Liouville boundary integrals. -/
theorem assemblyContinuum : _root_.KPZJT.AssemblyContinuum := by
  sorry

/-- **Theorem 12.1(2)** (finite-size Askey–Wilson contour formula, resonant USW matrix
extension, removable continuation, height grading, and the four-part scaling dictionary;
combining Theorem 1.2, Corollary 5.2, and Theorem 1.4). -/
theorem assemblyFiniteContours : _root_.KPZJT.AssemblyFiniteContours := by
  sorry

/-- **Theorem 12.1(3)** (exact lifted open-ASEP transfer formula, all-parameter stationary
ASEP-to-KPZ limits, bulk soft-edge Liouville/JT Hamiltonian convergence, boundary-distribution
asymptotics, spectral pairing, Mellin transform, and EOW tension shift `μ_u = u - 1/2`,
`μ_v = v - 1/2`; combining Theorems 4.2, 4.5, 4.8, 1.5, 6.6, 7.3, and Proposition 7.5). -/
theorem assemblyTransfer : _root_.KPZJT.AssemblyTransfer := by
  sorry

/-- **Theorem 12.1(4)** (interval reparametrization pushforward, stationary gap law at
variance 2, suppressive deformation exact length density and all-orders small-length
expansion, and augmented cutting and gluing rules; combining Theorems 9.1, 10.5,
Corollary 10.6, and Theorem 9.3). -/
theorem assemblyInterval : _root_.KPZJT.AssemblyInterval := by
  sorry

/-- **Theorem 12.1(5)** (projective `PSL(2, ℝ)` circle action and Haar measure, circle
obstructions, canonical endpoint conditioning and untilting, exact Bauerschmidt–Losev–Wildemann
circle Schwarzian quotient construction, and endpoint-power obstruction; combining
Theorem 2.4, Propositions 11.1, 11.5, Lemma 11.2, and Theorem 11.3). -/
theorem assemblyCircle : _root_.KPZJT.AssemblyCircle := by
  sorry

/-- **Theorem 1.1 & Proposition 8.1** (stationary transforms and Liouville boundary
amplitudes: Feynman–Kac representation, entire Brownian numerator, exact zero-mode
integration, divergence for `u + v ≤ 0`, unique entire division by `Γ(u + v)`, and
normalized stationary law). -/
theorem amplitude : _root_.KPZJT.AmplitudeClaim := by
  sorry

/-- **Theorem 1.3** (nested Barnes contour formula and removal of parameter singularities:
admissible contour existence, independence and holomorphy on the regular domain,
identification with `Γ(u + v)` times the Brownian numerator, unique entire regularization,
and stationary transform ratio). -/
theorem barnesContour : _root_.KPZJT.BarnesContourClaim := by
  sorry

/-- **Theorem 10.8 & Supplement Theorem S7.4** (constrained small-area variational limit
`a J_sup(a) → 2π coth π` and unique half-line minimizing profile). -/
theorem variational : _root_.KPZJT.Geometry.VariationalClaim := by
  sorry

/-- **Full paper target**: the combined conjunction of all five clauses of Theorem 12.1
together with the standalone amplitude, Barnes contour, and variational claims. -/
theorem paperFull : _root_.KPZJT.PaperFullTarget := by
  sorry

end KPZJT
