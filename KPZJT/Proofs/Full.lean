import KPZJT.Proofs.Assembly
import KPZJT.Proofs.Stationarity
import KPZJT.Proofs.FeynmanKac
import KPZJT.Proofs.Transfer
import KPZJT.Proofs.FiniteMainQContour
import KPZJT.Proofs.FiniteAuxPropagation
import KPZJT.Proofs.SpectralDictionaryJordan
import KPZJT.Proofs.GeometryOscillatorIdentification
import KPZJT.Proofs.GeometryVariational
import KPZJT.Proofs.CircleMass

namespace KPZJT

theorem assembleFull (barnes : BarnesContourClaim)
    (invariance : ∀ σ : ℝ, 0 < σ →
      Geometry.ProjectivelyInvariant (Geometry.unquotientedSchwarzian σ)) :
    KPZJT.PaperFullTarget := by
  exact assemblePaper stationarityClaim amplitudeClaim barnes
    ⟨mainQContour,uswResonant,awRemovableRatio,awHeightGrading,
      dictionaryClaim_of_limits mainQContour awHeightGrading asepLimit amplitudeClaim barnes⟩
    ⟨finiteTransfer,asepLimit,asepLimitAll_of_barnes barnes,transferClaim⟩
    (fun _ _ => Geometry.intervalGeometry) (assemblyCircle_of_invariance invariance)
    Geometry.variationalClaim

end KPZJT
