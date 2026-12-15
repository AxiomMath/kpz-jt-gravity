import KPZJT.Proofs.AuxScaled
import KPZJT.Proofs.FiniteReservoir

open Filter
open scoped Topology
namespace KPZJT

variable {L u v r s : ℝ}

theorem aux_tv_left (hL : 0 < L) (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun N => ∑ τ : Configuration (N+1),
      |asepMass (qN L (N+1)) (scaledRates L (N+1) u v r s) τ -
        asepMass (qN L (N+1)) (scaledRates L (N+1) u v (r+1) s) τ|) atTop (𝓝 0) :=
  Aux.tv_left hL hu hr hs (aux_pair_limit hL hu hr hs)

theorem aux_tv_right (hL : 0 < L) (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun N => ∑ τ : Configuration (N+1),
      |asepMass (qN L (N+1)) (scaledRates L (N+1) u v r s) τ -
        asepMass (qN L (N+1)) (scaledRates L (N+1) u v r (s+1)) τ|) atTop (𝓝 0) :=
  Aux.tv_right hL hu hr hs (aux_pair_limit hL hu hr hs)

end KPZJT
