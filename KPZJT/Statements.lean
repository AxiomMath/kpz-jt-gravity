module

public import KPZJT.Claims.Assembly

/-!
# Headline Statements for *Correspondence between open KPZ and JT gravity*

Collects the five §12 assembly clauses of Theorem 12.1 (`AssemblyContinuum`,
`AssemblyFiniteContours`, `AssemblyTransfer`, `AssemblyInterval`, `AssemblyCircle`)
together with the standalone analytic and variational headline claims
(`AmplitudeClaim`, `BarnesContourClaim`, `Geometry.VariationalClaim`) for
Ghosal, Matsui, Watanabe, Yang, and Zhou,
*Correspondence between open KPZ and JT gravity*.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace KPZJT

/-- Combined full-paper target packaging all five clauses of Theorem 12.1
together with the standalone amplitude, Barnes contour, and variational claims. -/
def PaperFullTarget : Prop :=
  _root_.KPZJT.AssemblyContinuum ∧
  _root_.KPZJT.AssemblyFiniteContours ∧
  _root_.KPZJT.AssemblyTransfer ∧
  _root_.KPZJT.AssemblyInterval ∧
  _root_.KPZJT.AssemblyCircle ∧
  _root_.KPZJT.AmplitudeClaim ∧
  _root_.KPZJT.BarnesContourClaim ∧
  _root_.KPZJT.Geometry.VariationalClaim

end KPZJT
