import KPZJT.Proofs.SpectralBarnesAmplitude
import KPZJT.Proofs.SpectralBarnes
import KPZJT.Proofs.SpectralBarnesGrowth
import KPZJT.Proofs.SpectralMellin

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace KPZJT

set_option maxHeartbeats 1000000

private def besselVertex (p x : ℝ) := besselImag (p/2) (2 * Real.exp (-x/2))

private def endpointVertex (a p x : ℝ) := Real.exp (-a*x) * besselVertex p x

private def interiorVertex (a p q x : ℝ) := Real.exp (-a*x) * besselVertex p x * besselVertex q x

private def leftExponent {d : ℕ} (u : ℝ) (ell : Fin (d+1) → ℝ) := u + ell 0/2

private def rightExponent {d : ℕ} (v : ℝ) (ell : Fin (d+1) → ℝ) := v - ell (Fin.last d)/2

private def interiorExponent {d : ℕ} (ell : Fin (d+1) → ℝ) (i : Fin d) :=
  (ell i.succ - ell i.castSucc)/2

private def vertexFactor {d : ℕ} (u v : ℝ) (ell s : Fin (d+1) → ℝ) :
    Fin (d+2) → ℝ → ℝ :=
  Fin.cons (endpointVertex (leftExponent u ell) (s 0))
    (Fin.snoc (fun i : Fin d => interiorVertex (interiorExponent ell i) (s i.castSucc) (s i.succ))
      (endpointVertex (rightExponent v ell) (s (Fin.last d))))

private theorem vertexFactor_integrable {d : ℕ} (u v : ℝ) (ell s : Fin (d+1) → ℝ)
    (hu : 0 < leftExponent u ell) (hv : 0 < rightExponent v ell)
    (he : ∀ i, 0 < interiorExponent ell i) (i : Fin (d+2)) :
    Integrable (vertexFactor u v ell s i) := by
  cases i using Fin.cases with
  | zero => exact (boundaryMellin.2 _ _ hu).1
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      simp only [vertexFactor,Fin.cons_succ,Fin.snoc_last]
      change Integrable (fun x => Real.exp (-rightExponent v ell*x)*besselImag
        (s (Fin.last d)/2) (2*Real.exp (-x/2)))
      exact (boundaryMellin.2 _ _ hv).1
    | cast i =>
      simp only [vertexFactor,Fin.cons_succ,Fin.snoc_castSucc]
      change Integrable (fun x => Real.exp (-interiorExponent ell i*x)*besselImag
        (s i.castSucc/2) (2*Real.exp (-x/2))*besselImag (s i.succ/2) (2*Real.exp (-x/2)))
      exact (besselImag_productMellin _ (s i.castSucc/2) (s i.succ/2) (he i)).1

private theorem besselVertex_measurable : Measurable (fun z : ℝ × ℝ => besselVertex z.1 z.2) := by
  have hm : Measurable (fun z : ℝ × ℝ => (z.1/2, 2*Real.exp (-z.2/2))) := by fun_prop
  change Measurable ((fun z : ℝ × ℝ => besselImag z.1 z.2) ∘ fun z : ℝ × ℝ => (z.1/2, 2*Real.exp (-z.2/2)))
  exact Measurable.comp (g := fun z : ℝ × ℝ => besselImag z.1 z.2)
    (f := fun z : ℝ × ℝ => (z.1/2, 2*Real.exp (-z.2/2))) measurable_besselImag hm

private theorem vertexFactor_measurable {d : ℕ} (u v : ℝ) (ell : Fin (d+1) → ℝ) (i : Fin (d+2)) :
    Measurable (fun z : (Fin (d+1) → ℝ) × (Fin (d+2) → ℝ) => vertexFactor u v ell z.1 i (z.2 i)) := by
  have hb (k : Fin (d+1)) : Measurable
      (fun z : (Fin (d+1) → ℝ) × (Fin (d+2) → ℝ) => besselVertex (z.1 k) (z.2 i)) := by
    have hm : Measurable (fun z : (Fin (d+1) → ℝ) × (Fin (d+2) → ℝ) => (z.1 k,z.2 i)) := by fun_prop
    exact Measurable.comp (g := fun z : ℝ × ℝ => besselVertex z.1 z.2)
      (f := fun z : (Fin (d+1) → ℝ) × (Fin (d+2) → ℝ) => (z.1 k,z.2 i)) besselVertex_measurable hm
  have hn (a : ℝ) : Measurable
      (fun z : (Fin (d+1) → ℝ) × (Fin (d+2) → ℝ) => Real.exp (-a * z.2 i)) := by fun_prop
  cases i using Fin.cases with
  | zero => exact (hn _).mul (hb 0)
  | succ j =>
    cases j using Fin.lastCases with
    | last => simpa only [vertexFactor,Fin.cons_succ,Fin.snoc_last,endpointVertex,Pi.mul_def] using
        (hn (rightExponent v ell)).mul (hb (Fin.last d))
    | cast j => simpa only [vertexFactor,Fin.cons_succ,Fin.snoc_castSucc,interiorVertex,Pi.mul_def] using
        ((hn (interiorExponent ell j)).mul (hb j.castSucc)).mul (hb j.succ)

private theorem abs_besselVertex_le_zero (p x : ℝ) : |besselVertex p x| ≤ besselVertex 0 x := by
  simpa only [besselVertex,zero_div] using
    abs_besselImag_le_zero (p/2) (2 * Real.exp (-x/2)) (by positivity)

private theorem abs_vertexFactor_le_zero {d : ℕ} (u v : ℝ) (ell s : Fin (d+1) → ℝ)
    (i : Fin (d+2)) (x : ℝ) : |vertexFactor u v ell s i x| ≤ vertexFactor u v ell 0 i x := by
  have he (a p : ℝ) : |endpointVertex a p x| ≤ endpointVertex a 0 x := by
    simp only [endpointVertex,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_besselVertex_le_zero _ _) (Real.exp_nonneg _)
  have hm (a p q : ℝ) : |interiorVertex a p q x| ≤ interiorVertex a 0 0 x := by
    simp only [interiorVertex,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_besselVertex_le_zero _ _) (Real.exp_nonneg _))
      (abs_besselVertex_le_zero _ _) (abs_nonneg _)
      (mul_nonneg (Real.exp_nonneg _) ((abs_nonneg _).trans (abs_besselVertex_le_zero p x)))
  cases i using Fin.cases with
  | zero => exact he _ _
  | succ j =>
    cases j using Fin.lastCases with
    | last => simpa only [vertexFactor,Fin.cons_succ,Fin.snoc_last,Pi.zero_apply] using
        (he (rightExponent v ell) (s (Fin.last d)))
    | cast j => simpa only [vertexFactor,Fin.cons_succ,Fin.snoc_castSucc,Pi.zero_apply] using
        (hm (interiorExponent ell j) (s j.castSucc) (s j.succ))

private theorem vertexExponent_sum {d : ℕ} (u v : ℝ) (ell : Fin (d+1) → ℝ)
    (x : Fin (d+2) → ℝ) :
    (-u*x 0-v*x (Fin.last (d+1))) + ∑ i, ell i*(x i.succ-x i.castSucc)/2 =
      (-leftExponent u ell*x 0-rightExponent v ell*x (Fin.last (d+1))) +
        ∑ i : Fin d, -interiorExponent ell i*x i.succ.castSucc := by
  have hs : (∑ i : Fin (d+1), ell i*x i.succ/2) =
      (∑ i : Fin d, ell i.castSucc*x i.succ.castSucc/2) +
        ell (Fin.last d)*x (Fin.last (d+1))/2 := by
    rw [Fin.sum_univ_castSucc]
    rfl
  have hc : (∑ i : Fin (d+1), ell i*x i.castSucc/2) =
      ell 0*x 0/2 + ∑ i : Fin d, ell i.succ*x i.succ.castSucc/2 := by
    rw [Fin.sum_univ_succ]
    rfl
  have hm : (∑ i : Fin d, -interiorExponent ell i*x i.succ.castSucc) =
      (∑ i : Fin d, ell i.castSucc*x i.succ.castSucc/2) -
        ∑ i : Fin d, ell i.succ*x i.succ.castSucc/2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold interiorExponent; ring
  simp_rw [mul_sub,sub_div]
  rw [Finset.sum_sub_distrib,hs,hc,hm]
  unfold leftExponent rightExponent
  ring

private theorem besselVertex_product {d : ℕ} (u v : ℝ) (ell s : Fin (d+1) → ℝ)
    (x : Fin (d+2) → ℝ) :
    Real.exp (-u*x 0-v*x (Fin.last (d+1))) *
      (∏ i : Fin (d+1), Real.exp (ell i*(x i.succ-x i.castSucc)/2) *
        (besselVertex (s i) (x i.castSucc)*besselVertex (s i) (x i.succ))) =
      ∏ i : Fin (d+2), vertexFactor u v ell s i (x i) := by
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← mul_assoc,← Real.exp_add,vertexExponent_sum]
  have hl : (∏ i : Fin (d+1), besselVertex (s i) (x i.castSucc)) =
      besselVertex (s 0) (x 0) * ∏ i : Fin d, besselVertex (s i.succ) (x i.succ.castSucc) := by
    rw [Fin.prod_univ_succ]
    rfl
  have hr : (∏ i : Fin (d+1), besselVertex (s i) (x i.succ)) =
      (∏ i : Fin d, besselVertex (s i.castSucc) (x i.succ.castSucc)) *
        besselVertex (s (Fin.last d)) (x (Fin.last (d+1))) := by
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [Finset.prod_mul_distrib,hl,hr,Fin.prod_univ_succ]
  conv_rhs => arg 2; rw [Fin.prod_univ_castSucc]
  simp only [vertexFactor,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc,interiorVertex,endpointVertex]
  simp only [Finset.prod_mul_distrib,← Real.exp_sum,Fin.succ_castSucc,Fin.succ_last,sub_eq_add_neg,Real.exp_add]
  ring

private def reciprocalWeight (s : ℝ) :=
  ‖reciprocalGamma (Complex.I*(s : ℂ))*reciprocalGamma (-(Complex.I*(s : ℂ)))‖

private theorem reciprocalPair_eq_ofReal (s : ℝ) :
    reciprocalGamma (Complex.I*(s : ℂ))*reciprocalGamma (-(Complex.I*(s : ℂ))) =
      ((s*Real.sinh (Real.pi*s)/Real.pi : ℝ) : ℂ) := by
  have harg : (Real.pi : ℂ)*(Complex.I*(s : ℂ)) = ((Real.pi*s : ℝ) : ℂ)*Complex.I := by
    push_cast
    ring
  rw [reciprocalGamma_pair_formula,harg,Complex.sin_mul_I,← Complex.ofReal_sinh,Complex.ofReal_div,
    Complex.ofReal_mul,← mul_div_assoc]
  congr 1
  rw [show -(Complex.I * (s : ℂ)) * ((Real.sinh (Real.pi * s) : ℂ) * Complex.I) =
      -(Complex.I^2)*((s : ℂ)*Real.sinh (Real.pi*s)) by ring,Complex.I_sq,neg_neg,one_mul]

private theorem reciprocalWeight_eq (s : ℝ) : reciprocalWeight s = s*Real.sinh (Real.pi*s)/Real.pi := by
  have hnn : 0 ≤ s*Real.sinh (Real.pi*s)/Real.pi := by
    refine div_nonneg ?_ Real.pi_pos.le
    rcases le_total 0 s with hs | hs
    · exact mul_nonneg hs (Real.sinh_nonneg_iff.2 (mul_nonneg Real.pi_pos.le hs))
    · exact mul_nonneg_of_nonpos_of_nonpos hs (Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hs))
  rw [reciprocalWeight,reciprocalPair_eq_ofReal,Complex.norm_real,Real.norm_of_nonneg hnn]

private theorem reciprocalWeight_cast (s : ℝ) : (reciprocalWeight s : ℂ) =
    reciprocalGamma (Complex.I*(s : ℂ))*reciprocalGamma (-(Complex.I*(s : ℂ))) := by
  rw [reciprocalWeight_eq,reciprocalPair_eq_ofReal]

/-- The full-line Liouville spectral density in the coordinate of the Barnes integral. -/
def liouvilleSpectralWeight (t s : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * (Real.exp (-(t/4)*s^2)*reciprocalWeight s)

theorem liouvilleSpectralWeight_eq (t s : ℝ) :
    liouvilleSpectralWeight t s = (2*Real.pi^2)⁻¹ * (Real.exp (-(t/4)*s^2)*Real.sinh (Real.pi*s)*s) := by
  rw [liouvilleSpectralWeight,reciprocalWeight_eq]
  field_simp [Real.pi_ne_zero]

private theorem liouvilleSpectralWeight_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (liouvilleSpectralWeight t) :=
  (verticalGaussian_integrable (div_pos ht (by norm_num : (0 : ℝ) < 4))).const_mul _

private theorem continuous_liouvilleSpectralWeight (t : ℝ) : Continuous (liouvilleSpectralWeight t) := by
  rw [funext (liouvilleSpectralWeight_eq t)]
  fun_prop

private theorem integrable_besselProduct {d : ℕ} (t ell : Fin (d+1) → ℝ) (u v : ℝ)
    (ht : ∀ i, 0 < t i) (hu : 0 < leftExponent u ell) (hv : 0 < rightExponent v ell)
    (he : ∀ i, 0 < interiorExponent ell i) :
    Integrable (fun z : (Fin (d+1) → ℝ) × (Fin (d+2) → ℝ) =>
      (∏ i, liouvilleSpectralWeight (t i) (z.1 i)) * (∏ i, vertexFactor u v ell z.1 i (z.2 i)))
      (volume.prod volume) := by
  have hW := Integrable.fintype_prod (fun i => liouvilleSpectralWeight_integrable (ht i))
  have hV := Integrable.fintype_prod (fun i => vertexFactor_integrable u v ell 0 hu hv he i)
  refine (hW.mul_prod hV).mono ?_ (ae_of_all _ fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    exact ((continuous_finsetProd _ fun i _ => (continuous_liouvilleSpectralWeight (t i)).comp
      ((continuous_apply i).comp continuous_fst)).measurable).mul
      (Finset.measurable_prod _ fun i _ => vertexFactor_measurable u v ell i)
  · simp only [norm_mul,norm_prod]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    exact (abs_vertexFactor_le_zero u v ell z.1 i (z.2 i)).trans (le_abs_self _)

private theorem liouvilleSpectralChain_integral {d : ℕ} (t ell : Fin (d+1) → ℝ) (u v : ℝ)
    (ht : ∀ i, 0 < t i) (hu : 0 < leftExponent u ell) (hv : 0 < rightExponent v ell)
    (he : ∀ i, 0 < interiorExponent ell i)
    (hK : ∀ i a b, liouvilleKernel (t i) a b = ∫ s,
      liouvilleSpectralWeight (t i) s * (besselVertex s a*besselVertex s b)) :
    (∫ x, liouvilleSpectralChain t ell u v x) =
      ∫ s, (∏ i, liouvilleSpectralWeight (t i) (s i)) *
        ∏ i : Fin (d+2), ∫ x, vertexFactor u v ell s i x := by
  let F := fun (s : Fin (d+1) → ℝ) (x : Fin (d+2) → ℝ) =>
    (∏ i, liouvilleSpectralWeight (t i) (s i)) * (∏ i, vertexFactor u v ell s i (x i))
  have hF : Integrable (Function.uncurry F) (volume.prod volume) :=
    integrable_besselProduct t ell u v ht hu hv he
  have hX (s : Fin (d+1) → ℝ) : (∫ x, F s x) =
      (∏ i, liouvilleSpectralWeight (t i) (s i)) *
        ∏ i : Fin (d+2), ∫ x, vertexFactor u v ell s i x := by
    unfold F
    rw [integral_const_mul,integral_fintype_prod_volume_eq_prod]
  have hS (x : Fin (d+2) → ℝ) : (∫ s, F s x) = liouvilleSpectralChain t ell u v x := by
    have hf (s : Fin (d+1) → ℝ) : F s x = Real.exp (-u*x 0-v*x (Fin.last (d+1))) *
        ∏ i : Fin (d+1), Real.exp (ell i*(x i.succ-x i.castSucc)/2) *
          (liouvilleSpectralWeight (t i) (s i) * (besselVertex (s i) (x i.castSucc)*besselVertex (s i) (x i.succ))) := by
      unfold F
      rw [← besselVertex_product,mul_left_comm,← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by ring
    simp_rw [hf,integral_const_mul]
    rw [integral_fintype_prod_volume_eq_prod fun i (r : ℝ) =>
      Real.exp (ell i*(x i.succ-x i.castSucc)/2) *
        (liouvilleSpectralWeight (t i) r * (besselVertex r (x i.castSucc)*besselVertex r (x i.succ)))]
    simp_rw [integral_const_mul,← hK]
    rfl
  have h := integral_integral_swap hF
  simp only [hX,hS] at h
  exact h.symm

private def imaginaryPoint {n : ℕ} (s : Fin n → ℝ) (i : Fin n) : ℂ := Complex.I*(s i : ℂ)

private def realBarnesParams {n : ℕ} (u v : ℝ) (ell : Fin n → ℝ) : BarnesParams n :=
  (u,v,fun i => (ell i : ℂ))

private def endpointGamma (a p : ℝ) : ℂ :=
  Complex.Gamma ((a : ℂ)+Complex.I*(p/2 : ℝ))*Complex.Gamma ((a : ℂ)-Complex.I*(p/2 : ℝ))

private theorem integral_endpointVertex {a : ℝ} (ha : 0 < a) (p : ℝ) :
    Complex.ofReal (∫ x, endpointVertex a p x) = (2 : ℂ)⁻¹ * endpointGamma a p := by
  have h := (boundaryMellin.2 a (p/2) ha).2
  change 2*Complex.ofReal (∫ x, endpointVertex a p x) = endpointGamma a p at h
  rw [← h,← mul_assoc,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_mul]

private def transitionGamma {d : ℕ} (q : BarnesParams (d+1)) (s : Fin (d+1) → ℝ) (i : Fin d) :=
  ∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesTransitionArg q (imaginaryPoint s) i a b)

private theorem integral_interiorVertex {d : ℕ} (u v : ℝ) (ell s : Fin (d+1) → ℝ)
    (i : Fin d) (hi : 0 < interiorExponent ell i) :
    Complex.ofReal (∫ x, interiorVertex (interiorExponent ell i) (s i.castSucc) (s i.succ) x) =
      (4 : ℂ)⁻¹ * reciprocalGamma (-barnesDelta (realBarnesParams u v ell) i) *
        transitionGamma (realBarnesParams u v ell) s i := by
  let a := interiorExponent ell i
  let p := s i.castSucc/2
  let q := s i.succ/2
  let B := realBarnesParams u v ell
  let shift (b : Bool) (p : ℝ) : ℂ := if b then (p : ℂ) else -(p : ℂ)
  have harg (l r : Bool) : barnesTransitionArg B (imaginaryPoint s) i l r =
      (a : ℂ) + Complex.I*(shift l p + shift r q) := by
    have h' : ((a : ℝ) : ℂ) = ((ell i.succ : ℂ) - ell i.castSucc)/2 := by
      dsimp [a,interiorExponent]
      push_cast
      rfl
    rw [h']
    cases l <;> cases r <;>
      simp only [B,realBarnesParams,barnesTransitionArg,barnesDelta,barnesSign,imaginaryPoint,shift,p,q,
        Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] <;> push_cast <;> ring
  have hΓ : transitionGamma B s i =
      (Complex.Gamma ((a : ℂ)+Complex.I*(p+q))*Complex.Gamma ((a : ℂ)-Complex.I*(p+q))) *
      (Complex.Gamma ((a : ℂ)+Complex.I*(p-q))*Complex.Gamma ((a : ℂ)-Complex.I*(p-q))) := by
    unfold transitionGamma
    simp_rw [harg,Fintype.prod_bool,shift]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    push_cast
    rw [show (a : ℂ)+Complex.I*(-(p : ℂ)+-(q : ℂ)) = (a : ℂ)-Complex.I*(p+q) by ring,
      show (a : ℂ)+Complex.I*(-(p : ℂ)+q) = (a : ℂ)-Complex.I*(p-q) by ring,
      show (a : ℂ)+Complex.I*((p : ℂ)+-(q : ℂ)) = (a : ℂ)+Complex.I*(p-q) by ring]
    ring
  have h := (besselImag_productMellin a p q hi).2
  change (4*Real.Gamma (2*a) : ℂ) *
    Complex.ofReal (∫ x, interiorVertex a (s i.castSucc) (s i.succ) x) = _ at h
  rw [← hΓ] at h
  have hδ : -barnesDelta B i = ((2*a : ℝ) : ℂ) := by
    dsimp [B,realBarnesParams,barnesDelta,a,interiorExponent]
    push_cast
    ring
  have hG : (Complex.Gamma (((2*a : ℝ) : ℂ))) ≠ 0 := by
    rw [Complex.Gamma_ofReal,Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (mul_pos two_pos hi)).ne'
  change _ = (4 : ℂ)⁻¹ * reciprocalGamma (-barnesDelta B i) * transitionGamma B s i
  rw [Complex.Gamma_ofReal] at hG
  rw [hδ,reciprocalGamma,Complex.Gamma_ofReal,← mul_inv,← h,
    ← mul_assoc,inv_mul_cancel₀ (mul_ne_zero (by norm_num) hG),one_mul]

private theorem endpointGamma_product {d : ℕ} (u v : ℝ) (ell s : Fin (d+1) → ℝ) :
    (∏ a : Bool, Complex.Gamma ((realBarnesParams u v ell).1 +
      ((realBarnesParams u v ell).2.2 0 + barnesSign a * imaginaryPoint s 0)/2) *
      Complex.Gamma ((realBarnesParams u v ell).2.1 -
      ((realBarnesParams u v ell).2.2 (Fin.last d) + barnesSign a * imaginaryPoint s (Fin.last d))/2)) =
    endpointGamma (leftExponent u ell) (s 0) * endpointGamma (rightExponent v ell) (s (Fin.last d)) := by
  let B := realBarnesParams u v ell
  let shift (b : Bool) (p : ℝ) : ℂ := if b then (p/2 : ℝ) else -(p/2 : ℝ)
  have hu (b : Bool) : B.1 + (B.2.2 0+barnesSign b * imaginaryPoint s 0)/2 =
      (leftExponent u ell : ℂ) + Complex.I*shift b (s 0) := by
    cases b <;> simp [B,realBarnesParams,barnesSign,imaginaryPoint,leftExponent,shift] <;> ring
  have hv (b : Bool) : B.2.1 - (B.2.2 (Fin.last d)+barnesSign b * imaginaryPoint s (Fin.last d))/2 =
      (rightExponent v ell : ℂ) - Complex.I*shift b (s (Fin.last d)) := by
    cases b <;> simp [B,realBarnesParams,barnesSign,imaginaryPoint,rightExponent,shift] <;> ring
  change (∏ b : Bool, Complex.Gamma (B.1 + (B.2.2 0+barnesSign b * imaginaryPoint s 0)/2) *
    Complex.Gamma (B.2.1 - (B.2.2 (Fin.last d)+barnesSign b * imaginaryPoint s (Fin.last d))/2)) = _
  simp_rw [hu,hv,Fintype.prod_bool,shift,endpointGamma]
  simp only [Bool.false_eq_true,ite_false,ite_true,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  ring

private theorem vertexIntegral_product {d : ℕ} (u v : ℝ) (ell s : Fin (d+1) → ℝ)
    (hu : 0 < leftExponent u ell) (hv : 0 < rightExponent v ell)
    (he : ∀ i, 0 < interiorExponent ell i) :
    Complex.ofReal (∏ i : Fin (d+2), ∫ x, vertexFactor u v ell s i x) =
      (4 : ℂ)⁻¹^(d+1) *
      (endpointGamma (leftExponent u ell) (s 0) * endpointGamma (rightExponent v ell) (s (Fin.last d))) *
      (∏ i : Fin d, reciprocalGamma (-barnesDelta (realBarnesParams u v ell) i)) *
        ∏ i : Fin d, transitionGamma (realBarnesParams u v ell) s i := by
  rw [Complex.ofReal_prod,Fin.prod_univ_succ]
  conv_lhs => arg 2; rw [Fin.prod_univ_castSucc]
  simp only [vertexFactor,Fin.cons_zero,Fin.cons_succ,Fin.snoc_castSucc,Fin.snoc_last]
  simp_rw [integral_endpointVertex hu,integral_endpointVertex hv,integral_interiorVertex u v ell s _ (he _)]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Fintype.card_fin,Finset.card_univ,pow_succ]
  have hc : ((2 : ℂ)⁻¹)*((2 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by norm_num
  linear_combination
    (endpointGamma (leftExponent u ell) (s 0) * endpointGamma (rightExponent v ell) (s (Fin.last d)) *
      ((4 : ℂ)⁻¹)^d * (∏ i : Fin d, reciprocalGamma (-barnesDelta (realBarnesParams u v ell) i)) *
        ∏ i : Fin d, transitionGamma (realBarnesParams u v ell) s i) * hc

private theorem spectralWeight_product {n : ℕ} (t s : Fin n → ℝ) :
    Complex.ofReal (∏ i, liouvilleSpectralWeight (t i) (s i)) =
      ((2 * (Real.pi : ℂ))⁻¹)^n * (∏ i, (Real.exp (-(t i/4)*(s i)^2) : ℂ)) *
        ∏ i, reciprocalGamma (imaginaryPoint s i)*reciprocalGamma (-imaginaryPoint s i) := by
  simp only [liouvilleSpectralWeight,Complex.ofReal_prod,Complex.ofReal_mul,
    reciprocalWeight_cast,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,imaginaryPoint]
  push_cast
  rw [mul_assoc]

private theorem spectralExponential_product {n : ℕ} (t ell s : Fin n → ℝ) :
    (Real.exp (∑ i, t i*(ell i)^2/4) : ℂ) * (∏ i, (Real.exp (-(t i/4)*(s i)^2) : ℂ)) =
      Complex.exp ((∑ i, (t i : ℂ) * ((ell i : ℂ)^2 + (imaginaryPoint s i)^2)) / 4) := by
  rw [← Complex.ofReal_prod,← Real.exp_sum,← Complex.ofReal_mul,← Real.exp_add,Complex.ofReal_exp]
  congr 1
  push_cast
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [imaginaryPoint,mul_pow,Complex.I_sq]
  ring

private theorem barnesVertical_normalization :
    (8 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = (2 * (Real.pi : ℂ))⁻¹ * (4 : ℂ)⁻¹ := by
  field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  norm_num

private theorem verticalDensity_eq {d : ℕ} (t ell s : Fin (d+1) → ℝ) (u v : ℝ)
    (hu : 0 < leftExponent u ell) (hv : 0 < rightExponent v ell)
    (he : ∀ i, 0 < interiorExponent ell i) :
    ((Real.exp (∑ i, t i*(ell i)^2/4) * ((∏ i, liouvilleSpectralWeight (t i) (s i)) *
      ∏ i : Fin (d+2), ∫ x, vertexFactor u v ell s i x) : ℝ) : ℂ) =
    (8 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ (d+1) *
      (∏ i : Fin d, reciprocalGamma (-barnesDelta (realBarnesParams u v ell) i)) *
      barnesPullback t (realBarnesParams u v ell) (verticalBarnesFamily (d+1)) s := by
  let q := realBarnesParams u v ell
  have hp : (verticalBarnesFamily (d+1)).point s = imaginaryPoint s :=
    funext (verticalBarnesFamily_point s)
  simp only [Complex.ofReal_mul]
  rw [spectralWeight_product,vertexIntegral_product u v ell s hu hv he,
    barnesPullback,barnesIntegrand,hp,endpointGamma_product]
  simp only [verticalBarnesFamily_derivative]
  change _ = ((8 * (Real.pi : ℂ) * Complex.I)⁻¹)^(d+1) *
    (∏ i : Fin d, reciprocalGamma (-barnesDelta q i)) *
      ((Complex.exp ((∑ i, (t i : ℂ) * ((ell i : ℂ)^2 + (imaginaryPoint s i)^2)) / 4) *
        (∏ i, reciprocalGamma (imaginaryPoint s i) * reciprocalGamma (-imaginaryPoint s i)) *
        (endpointGamma (leftExponent u ell) (s 0) * endpointGamma (rightExponent v ell) (s (Fin.last d))) *
        (∏ i : Fin d, transitionGamma q s i)) * ∏ _ : Fin (d+1), Complex.I)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hc : ((8 * (Real.pi : ℂ) * Complex.I)⁻¹)^(d+1) * Complex.I^(d+1) =
      ((2 * (Real.pi : ℂ))⁻¹)^(d+1) * ((4 : ℂ)⁻¹)^(d+1) := by
    rw [← mul_pow, barnesVertical_normalization,mul_pow]
  rw [← spectralExponential_product]
  linear_combination -((Real.exp (∑ i, t i*(ell i)^2/4) : ℂ) *
    (∏ i, (Real.exp (-(t i/4)*(s i)^2) : ℂ)) *
    (∏ i, reciprocalGamma (imaginaryPoint s i) * reciprocalGamma (-imaginaryPoint s i)) *
    (endpointGamma (leftExponent u ell) (s 0) * endpointGamma (rightExponent v ell) (s (Fin.last d))) *
    (∏ i : Fin d, reciprocalGamma (-barnesDelta q i)) * (∏ i : Fin d, transitionGamma q s i)) * hc

/-- The bridge Feynman–Kac kernel is represented by the full-line Bessel integral. -/
def LiouvilleSpectralExpansion : Prop := ∀ t a b : ℝ, 0 < t →
    liouvilleKernel t a b = ∫ s, liouvilleSpectralWeight t s *
      (besselImag (s/2) (2 * Real.exp (-a/2)) * besselImag (s/2) (2 * Real.exp (-b/2)))

/-- In the real vertical chamber the continuum Barnes value follows by integrating the
Mellin factors of the Liouville spectral expansion. -/
theorem barnesVertical_of_liouvilleSpectralExpansion (hK : LiouvilleSpectralExpansion)
    {L : ℝ} (hL : 0 < L) {d : ℕ} (p : Partition L (d+1)) (u v : ℝ) (ell : Fin (d+1) → ℝ)
    (hC : verticalChamber (realBarnesParams u v ell)) :
    barnesContourValue p.width (realBarnesParams u v ell) (verticalBarnesFamily (d+1)) =
      ordinaryAmplitude p u v (fun i => (ell i : ℂ)) := by
  have hu : 0 < leftExponent u ell := by
    have hu := hC.1
    simp [realBarnesParams,Complex.add_re,Complex.mul_re] at hu
    unfold leftExponent
    linarith
  have hv : 0 < rightExponent v ell := by
    have hv := hC.2.1
    simp [realBarnesParams,Complex.sub_re,Complex.mul_re] at hv
    unfold rightExponent
    linarith
  have he (i : Fin d) : 0 < interiorExponent ell i := by
    have he := hC.2.2 i
    simp [realBarnesParams,barnesDelta,Complex.sub_re] at he
    unfold interiorExponent
    linarith
  have hmon : Monotone ell := (Fin.strictMono_iff_lt_succ.2 (fun i => by
    have h := he i
    unfold interiorExponent at h
    linarith)).monotone
  have hs : 0 < u+v := by
    have hm := hmon (Fin.zero_le (Fin.last d))
    unfold leftExponent at hu
    unfold rightExponent at hv
    linarith
  rw [(liouvilleSpectralChain_amplitude hL p u v ell hs).2,
    liouvilleSpectralChain_integral p.width ell u v p.width_pos hu hv he
      (fun i a b => hK (p.width i) a b (p.width_pos i)),← integral_const_mul,← integral_complex_ofReal]
  simp_rw [verticalDensity_eq p.width ell _ u v hu hv he]
  rw [integral_const_mul,barnesContourValue]

end KPZJT
