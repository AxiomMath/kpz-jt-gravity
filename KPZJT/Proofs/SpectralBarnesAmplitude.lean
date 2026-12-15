import KPZJT.Proofs.AmplitudeBridge
import KPZJT.Proofs.SpectralBesselMellin

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace KPZJT

private def freeSpectralStep (t ell a b : ℝ) :=
  Real.exp (ell*(b-a)/2)*varianceTwoHeatDensity t a b

private theorem freeSpectralStep_gaussian {t : ℝ} (ht : 0 < t) (ell a b : ℝ) :
    freeSpectralStep t ell a b =
      Real.exp (t*ell^2/4)*gaussianPDFReal (a+t*ell) (2*t).toNNReal b := by
  unfold freeSpectralStep varianceTwoHeatDensity gaussianPDFReal
  rw [Real.coe_toNNReal _ (by positivity), show 2*Real.pi*(2*t) = 4*Real.pi*t by ring,
    show 2*(2*t) = 4*t by ring]
  have hExp : ell*(b-a)/2 + (-(b-a)^2/(4*t)) = t*ell^2/4 + (-(b-(a+t*ell))^2/(4*t)) := by
    field_simp [ht.ne']
    ring
  calc
    _ = (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (ell*(b-a)/2+ (-(b-a)^2/(4*t))) := by
      rw [Real.exp_add]
      ring
    _ = _ := by rw [hExp,Real.exp_add]; ring

private theorem freeSpectralStep_integrable {t : ℝ} (ht : 0 < t) (ell a : ℝ) :
    Integrable (freeSpectralStep t ell a) ∧ (∫ b, freeSpectralStep t ell a b) = Real.exp (t*ell^2/4) := by
  rw [show freeSpectralStep t ell a = fun b => _ from funext fun b =>
    freeSpectralStep_gaussian ht ell a b]
  have ht' : (2*t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos two_pos ht)).ne'
  refine ⟨(integrable_gaussianPDFReal _ _).const_mul _, ?_⟩
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ ht',mul_one]

private theorem freeSpectralStep_nonneg (t ell a b : ℝ) :
    0 ≤ freeSpectralStep t ell a b := by unfold freeSpectralStep varianceTwoHeatDensity; positivity

private def freeSpectralChain {n : ℕ} (t ell : Fin n → ℝ) (start : ℝ) (y : Fin n → ℝ) :=
  ∏ i : Fin n, freeSpectralStep (t i) (ell i)
    (Fin.cons (α := fun _ : Fin (n+1) => ℝ) start y i.castSucc) (y i)

private theorem freeSpectralChain_nonneg {n : ℕ} (t ell : Fin n → ℝ) (start : ℝ)
    (y : Fin n → ℝ) : 0 ≤ freeSpectralChain t ell start y :=
  Finset.prod_nonneg fun _ _ => freeSpectralStep_nonneg _ _ _ _

private theorem freeSpectralChain_measurable {n : ℕ} (t ell : Fin n → ℝ) (start : ℝ) :
    Measurable (freeSpectralChain t ell start) := by
  have hm (i : Fin (n+1)) : Measurable (fun y : Fin n → ℝ =>
      Fin.cons (α := fun _ : Fin (n+1) => ℝ) start y i) := by
    cases i using Fin.cases
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact measurable_pi_apply _
  unfold freeSpectralChain freeSpectralStep varianceTwoHeatDensity
  fun_prop

private theorem freeSpectralChain_integrable {n : ℕ} (t ell : Fin n → ℝ) (ht : ∀ i, 0 < t i) (start : ℝ) :
    Integrable (freeSpectralChain t ell start) ∧
      (∫ y, freeSpectralChain t ell start y) = Real.exp (∑ i, t i*(ell i)^2/4) := by
  induction n generalizing start with
  | zero =>
    simp only [freeSpectralChain, Fin.prod_univ_zero, Fin.sum_univ_zero, Real.exp_zero]
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac t := Measure.volume_pi_eq_dirac t
    rw [hvol]
    exact ⟨integrable_const _, by simp⟩
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
    let F := freeSpectralChain t ell start
    let R := fun a => freeSpectralChain (fun i : Fin n => t i.succ) (fun i => ell i.succ) a
    let S := Real.exp (∑ i : Fin n, t i.succ*(ell i.succ)^2/4)
    have hS (a : ℝ) : Integrable (R a) ∧ (∫ y, R a y) = S :=
      ih _ _ (fun i => ht i.succ) a
    have hEq (z : ℝ × (Fin n → ℝ)) : F (e.symm z) = freeSpectralStep (t 0) (ell 0) start z.1*R z.1 z.2 := by
      dsimp only [F,R,freeSpectralChain,e]
      simp only [Fin.prod_univ_succ,Fin.castSucc_succ,Fin.cons_succ,
        MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
        Fin.zero_succAbove]
      congr 2
    have hStep := freeSpectralStep_integrable (ht 0) (ell 0) start
    have hI : Integrable (F ∘ e.symm) (volume.prod volume) := by
      have hm := (freeSpectralChain_measurable t ell start).comp e.symm.measurable
      refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun a => ?_,?_⟩
      · change Integrable (fun y => F (e.symm (a,y)))
        simp_rw [hEq]
        exact (hS a).1.const_mul _
      · refine (hStep.1.mul_const S).congr (ae_of_all _ fun a => ?_)
        have hN (y : Fin n → ℝ) : ‖F (e.symm (a,y))‖ = F (e.symm (a,y)) :=
          Real.norm_of_nonneg (freeSpectralChain_nonneg _ _ _ _)
        change _ = ∫ y, ‖F (e.symm (a,y))‖
        simp_rw [hN,hEq]
        rw [integral_const_mul,(hS a).2]
    refine ⟨(he.symm.integrable_comp ((freeSpectralChain_measurable t ell start).aestronglyMeasurable)).mp hI,?_⟩
    change (∫ y, F y) = _
    rw [← he.symm.integral_comp e.symm.measurableEmbedding F]
    change (∫ z, F (e.symm z) ∂volume.prod volume) = _
    rw [integral_prod (fun z => F (e.symm z)) hI]
    simp_rw [hEq,integral_const_mul,(hS _).2]
    rw [integral_mul_const,hStep.2,Fin.sum_univ_succ,Real.exp_add]

/-- The Liouville part of the amplitude, with each tilt acting on the adjacent
Liouville endpoints. -/
def liouvilleSpectralChain {n : ℕ} (t ell : Fin n → ℝ) (u v : ℝ) (x : Fin (n+1) → ℝ) :=
  Real.exp (-u*x 0-v*x (Fin.last n)) *
    ∏ i, Real.exp (ell i*(x i.succ-x i.castSucc)/2)*liouvilleKernel (t i) (x i.castSucc) (x i.succ)

private def splitAmplitude (n : ℕ) : AmplitudePoints n ≃ᵐ (Fin (n+1) → ℝ) × (Fin n → ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).trans
      MeasurableEquiv.prodAssoc.symm |>.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.prodCongr
      (MeasurableEquiv.refl (Fin n → ℝ)))

private theorem splitAmplitude_preserving (n : ℕ) :
    MeasurePreserving (splitAmplitude n) volume volume := by
  have hA : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n))
  have hB : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ≃ᵐ (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) volume volume :=
    volume_preserving_prodAssoc.symm
  have hC : MeasurePreserving ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.prodCongr
      (MeasurableEquiv.refl (Fin n → ℝ))) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.prod
      (MeasurePreserving.id volume)
  exact hC.comp (hB.comp hA)

private theorem splitAmplitude_inverse {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    (splitAmplitude n).symm (x,y) = (x 0,fun i => (x i.succ,y i)) := by
  rfl

private theorem splitAmplitude_integrand {L : ℝ} {n : ℕ} (p : Partition L n) (u v : ℝ) (ell : Fin n → ℝ)
    (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    amplitudeIntegrand p u v (fun i => (ell i : ℂ)) ((splitAmplitude n).symm (x,y)) =
      ↑(liouvilleSpectralChain p.width ell u v x*freeSpectralChain p.width ell 0 y) := by
  rw [splitAmplitude_inverse]
  let Z := amplitudeVertices (x 0,fun i => (x i.succ,y i))
  let Y := Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 y
  have hX (i : Fin (n+1)) : (Z i).1 = x i := by cases i using Fin.cases <;> rfl
  have hY (i : Fin (n+1)) : (Z i).2 = Y i := by cases i using Fin.cases <;> rfl
  have hStep (i : Fin n) :
      tiltedJtKernel (ell i) (p.width i) (Z i.castSucc) (Z i.succ) =
        ↑((Real.exp (ell i*(x i.succ-x i.castSucc)/2)*liouvilleKernel (p.width i) (x i.castSucc) (x i.succ))*
          freeSpectralStep (p.width i) (ell i) (Y i.castSucc) (y i)) := by
    unfold tiltedJtKernel jtKernel jtHeight
    rw [hX,hX,hY,hY,show Y i.succ = y i from rfl]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    push_cast
    unfold freeSpectralStep
    push_cast
    rw [show (ell i : ℂ) * (((x i.succ : ℂ) + y i) / 2 -
        ((x i.castSucc : ℂ) + Y i.castSucc) / 2) =
        (ell i : ℂ) * ((x i.succ : ℂ) - x i.castSucc) / 2 +
          (ell i : ℂ) * ((y i : ℂ) - Y i.castSucc) / 2 by ring, Complex.exp_add]
    ring
  change Complex.exp (-(u : ℂ)*x 0-(v : ℂ)*(Z (Fin.last n)).1) *
    (∏ i, tiltedJtKernel (ell i) (p.width i) (Z i.castSucc) (Z i.succ)) = _
  rw [hX]
  simp_rw [hStep]
  rw [← Complex.ofReal_prod,Finset.prod_mul_distrib]
  unfold liouvilleSpectralChain freeSpectralChain
  push_cast
  rw [mul_assoc]

/-- Integrating out the independent free coordinate leaves the Liouville chain. -/
theorem liouvilleSpectralChain_amplitude {L : ℝ} (hL : 0 < L) {d : ℕ} (p : Partition L (d+1))
    (u v : ℝ) (ell : Fin (d+1) → ℝ) (hs : 0 < u+v) :
    Integrable (liouvilleSpectralChain p.width ell u v) ∧
      ordinaryAmplitude p u v (fun i => (ell i : ℂ)) =
        ↑(Real.exp (∑ i, p.width i*(ell i)^2/4) * ∫ x, liouvilleSpectralChain p.width ell u v x) := by
  have hs' : 0 < ((u : ℂ)+(v : ℂ)).re := by simpa
  obtain ⟨hA,_⟩ := amplitude_bridge_identity hL p u v (fun i => (ell i : ℂ)) hs'
  let n := d + 1
  let F := amplitudeIntegrand p u v (fun i => (ell i : ℂ))
  let e := splitAmplitude n
  let R := liouvilleSpectralChain p.width ell u v
  let S := freeSpectralChain p.width ell 0
  have hp := (splitAmplitude_preserving n).symm
  have hF : Integrable (F ∘ e.symm) (volume.prod volume) := hp.integrable_comp_of_integrable hA
  have hE (z : (Fin (n+1) → ℝ) × (Fin n → ℝ)) : F (e.symm z) = ↑(R z.1*S z.2) :=
    splitAmplitude_integrand p u v ell z.1 z.2
  have hR : Integrable (fun z : (Fin (n+1) → ℝ) × (Fin n → ℝ) => R z.1*S z.2)
      (volume.prod volume) := by
    refine hF.re.congr (ae_of_all _ fun z => ?_)
    change (F (e.symm z)).re = R z.1*S z.2
    rw [hE,Complex.ofReal_re]
  obtain ⟨hS,hSint⟩ := freeSpectralChain_integrable p.width ell p.width_pos 0
  let B := Real.exp (∑ i, p.width i*(ell i)^2/4)
  change (∫ y, S y) = B at hSint
  have hb : 0 < B := Real.exp_pos _
  have hRB : Integrable (fun x => R x*B) := by
    have hh := hR.integral_prod_left
    change Integrable (fun x => ∫ y, R x*S y) at hh
    simp_rw [integral_const_mul,hSint] at hh
    exact hh
  have hRI : Integrable R := (hRB.mul_const B⁻¹).congr (ae_of_all _ fun x => by
    change (R x*B)*B⁻¹ = R x
    rw [mul_assoc,mul_inv_cancel₀ hb.ne',mul_one])
  refine ⟨hRI,?_⟩
  change (∫ w, F w) = _
  rw [← hp.integral_comp e.symm.measurableEmbedding]
  change (∫ z, F (e.symm z) ∂volume.prod volume) = _
  simp_rw [hE]
  rw [integral_complex_ofReal]
  congr 1
  change (∫ z, R z.1*S z.2 ∂volume.prod volume) = B * ∫ x, R x
  rw [integral_prod_mul,hSint,mul_comm]

end KPZJT
