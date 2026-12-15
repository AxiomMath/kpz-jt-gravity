import KPZJT.Proofs.Continuation
import KPZJT.Proofs.SpectralBarnesAdmissible

namespace KPZJT

theorem barnesExistence : BarnesExistence := by
  intro L hL d p q hq
  exact exists_barnes_admissible p.width p.width_pos q hq

end KPZJT
