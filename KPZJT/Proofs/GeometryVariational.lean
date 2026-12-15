import KPZJT.Proofs.GeometryVariationalHalfLine
import KPZJT.Proofs.GeometryVariationalLimit

namespace KPZJT.Geometry

theorem variationalClaim : VariationalClaim :=
  fun _ hL => ⟨variationalLimit hL, halfLineMinimum⟩

end KPZJT.Geometry
