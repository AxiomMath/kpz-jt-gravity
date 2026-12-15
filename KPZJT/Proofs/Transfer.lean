import KPZJT.Proofs.LiftedPowers
import KPZJT.Proofs.SpectralBoundaryConvergence
import KPZJT.Proofs.SpectralPairing
import KPZJT.Proofs.SpectralMellin
namespace KPZJT

theorem transferClaim_of_boundary (hb : ∀ x y : ℝ, 0 < y → TransferBoundaryClaim x y) :
    TransferClaim := by
  refine ⟨fun _ ha => Mesh.base_resolvent ha, Mesh.base_power, ?_, spectralPairing, pairingAtEdge,
    boundaryMellin,hb,eowTension_exponents⟩
  intro k
  exact ⟨tiltedSemigroupClaim k,Mesh.tilted_power k,fun _ ha =>
    ⟨Mesh.continuumR ha, Mesh.tilted_solutions ha, Mesh.lifted_resolvent ha⟩⟩

theorem transferClaim : TransferClaim :=
  transferClaim_of_boundary fun x y _ => transferBoundaryClaim x y

end KPZJT
