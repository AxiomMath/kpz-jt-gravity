import KPZJT

/-!
# Satisfying the formal challenge

Unconditional proofs of every statement in `KPZJTChallenge` from the `KPZJT` library,
using only Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

set_option autoImplicit false

namespace KPZJT

/-- **Theorem 12.1(1)** (continuum correspondence: Robin SHE stationarity, entire Brownian
numerators, regularized Liouville amplitudes, and regularized Barnes integrals). -/
theorem assemblyContinuum : _root_.KPZJT.AssemblyContinuum :=
  paperFull_unconditional.1

/-- **Theorem 12.1(2)** (finite-size Askey–Wilson contour formula, resonant USW matrix
extension, removable continuation, height grading, and the four-part scaling dictionary). -/
theorem assemblyFiniteContours : _root_.KPZJT.AssemblyFiniteContours :=
  paperFull_unconditional.2.1

/-- **Theorem 12.1(3)** (exact lifted open-ASEP transfer formula, all-parameter stationary
ASEP-to-KPZ limits, bulk soft-edge Liouville/JT Hamiltonian convergence, boundary-distribution
asymptotics, spectral pairing, Mellin transform, and EOW tension shift). -/
theorem assemblyTransfer : _root_.KPZJT.AssemblyTransfer :=
  paperFull_unconditional.2.2.1

/-- **Theorem 12.1(4)** (interval reparametrization pushforward, stationary gap law at
variance 2, suppressive deformation exact length density and all-orders small-length
expansion, and augmented cutting and gluing rules). -/
theorem assemblyInterval : _root_.KPZJT.AssemblyInterval :=
  paperFull_unconditional.2.2.2.1

/-- **Theorem 12.1(5)** (projective `PSL(2, ℝ)` circle action and Haar measure, circle
obstructions, canonical endpoint conditioning and untilting, exact Bauerschmidt–Losev–Wildemann
circle Schwarzian quotient construction, and endpoint-power obstruction). -/
theorem assemblyCircle : _root_.KPZJT.AssemblyCircle :=
  paperFull_unconditional.2.2.2.2.1

/-- **Theorem 1.1 & Proposition 8.1** (stationary transforms and Liouville boundary
amplitudes). -/
theorem amplitude : _root_.KPZJT.AmplitudeClaim :=
  paperFull_unconditional.2.2.2.2.2.1

/-- **Theorem 1.3** (nested Barnes contour formula and removal of parameter singularities). -/
theorem barnesContour : _root_.KPZJT.BarnesContourClaim :=
  paperFull_unconditional.2.2.2.2.2.2.1

/-- **Theorem 10.8 & Supplement Theorem S7.4** (constrained small-area variational limit
`a J_sup(a) → 2π coth π` and unique half-line minimizing profile). -/
theorem variational : _root_.KPZJT.Geometry.VariationalClaim :=
  paperFull_unconditional.2.2.2.2.2.2.2

/-- **Full paper target**: the combined conjunction of all five clauses of Theorem 12.1
together with the standalone amplitude, Barnes contour, and variational claims. -/
theorem paperFull : _root_.KPZJT.PaperFullTarget :=
  paperFull_unconditional

end KPZJT
