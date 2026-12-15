import KPZJT.Proofs.Full
import KPZJT.Proofs.GeometryCircleChartTransport
import KPZJT.Proofs.GeometryCircleChartInvariance
import KPZJT.Proofs.SpectralBarnesEvaluation

set_option autoImplicit false

namespace KPZJT

theorem paperFull_unconditional : _root_.KPZJT.PaperFullTarget := by
  apply _root_.KPZJT.assembleFull _root_.KPZJT.barnesContourClaim
  intro σ hσ
  exact _root_.KPZJT.Geometry.unquotientedSchwarzian_invariant_of_chart σ
    (_root_.KPZJT.Geometry.circleChartEnhanced_map_dilation hσ)

end KPZJT
