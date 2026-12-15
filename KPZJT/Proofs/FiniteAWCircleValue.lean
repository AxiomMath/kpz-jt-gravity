import KPZJT.Proofs.FiniteAWWeight
import KPZJT.Proofs.FiniteAWNormalization
import KPZJT.Proofs.FiniteAWUnitCircle
import KPZJT.Proofs.FiniteAWMomentBasis

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace KPZJT

private theorem aw_trigReflection_integral {g : ℝ → ℂ} (hg : Continuous g)
    (hreflect : ∀ θ, g (2 * Real.pi - θ) = g θ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
  have hhalf := intervalIntegral.integral_comp_sub_left (f := g)
    (a := Real.pi) (b := 2 * Real.pi) (2 * Real.pi)
  simp_rw [hreflect] at hhalf
  rw [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at hhalf
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 Real.pi)
    (hg.intervalIntegrable Real.pi _), hhalf, two_mul]

theorem circleIntegral_awMomentWeight_eq_pairing {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (P : Polynomial ℂ) :
    circleIntegral (awMomentWeight (qPochhammer q) ![a,b,c,d]
        (fun z => P.eval ((z+z⁻¹)/2))) 0 1 =
      (4 * (Real.pi : ℂ) * Complex.I) * Polynomial.askeyWilsonPairing a b c d (q : ℂ) P 1 := by
  let G (θ : ℝ) := P.eval (Real.cos θ : ℂ) * Polynomial.askeyWilsonTrigWeight a b c d (q : ℂ) θ
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
  have hcont : Continuous G := by
    apply Continuous.mul
    · fun_prop
    · exact Polynomial.continuous_askeyWilsonTrigWeight ha hb hc hd hqc
  have hreflect (θ : ℝ) : G (2 * Real.pi - θ) = G θ := by
    simp only [G, Real.cos_two_pi_sub, Polynomial.askeyWilsonTrigWeight_two_pi_sub]
  have hpoint (θ : ℝ) :
    deriv (circleMap 0 1) θ *
        awMomentWeight (qPochhammer q) ![a,b,c,d] (fun z => P.eval ((z+z⁻¹)/2))
          (circleMap 0 1 θ) =
      Complex.I * G θ := by
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    have hcos : (Real.cos θ : ℂ) = (z+z⁻¹)/2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      simp only [z, neg_mul, Complex.exp_neg]
    have hw : awMomentWeight (qPochhammer q) ![a,b,c,d] (fun z => P.eval ((z+z⁻¹)/2)) z =
        P.eval ((z+z⁻¹)/2) * Polynomial.askeyWilsonLaurentWeight a b c d (q : ℂ) z / z := by
      rw [awMomentWeight, Polynomial.askeyWilsonLaurentWeight_def, Fin.prod_univ_four]
      have h₀ : (![a,b,c,d] : Fin 4 → ℂ) 0 = a := rfl
      have h₁ : (![a,b,c,d] : Fin 4 → ℂ) 1 = b := rfl
      have h₂ : (![a,b,c,d] : Fin 4 → ℂ) 2 = c := rfl
      have h₃ : (![a,b,c,d] : Fin 4 → ℂ) 3 = d := rfl
      have hzpow : (z^2)⁻¹ = z^(-2 : ℤ) := by rw [zpow_neg]; rfl
      simp only [h₀, h₁, h₂, h₃, hzpow, div_eq_mul_inv, mul_inv_rev,
        qPochhammer_eq_qPochhammerInf hq hq₁]
      ring
    rw [deriv_circleMap]
    simp only [circleMap_zero, Complex.ofReal_one, one_mul]
    change z * Complex.I * awMomentWeight (qPochhammer q) ![a,b,c,d]
      (fun z => P.eval ((z+z⁻¹)/2)) z = _
    rw [hw]
    dsimp only [G]
    rw [Polynomial.askeyWilsonTrigWeight_def, hcos]
    change z * Complex.I * (P.eval ((z+z⁻¹)/2) * Polynomial.askeyWilsonLaurentWeight a b c d (q : ℂ) z / z) =
      Complex.I * (P.eval ((z+z⁻¹)/2) * Polynomial.askeyWilsonLaurentWeight a b c d (q : ℂ) z)
    field_simp [hz]
  rw [circleIntegral]
  simp only [smul_eq_mul, hpoint, intervalIntegral.integral_const_mul,
    aw_trigReflection_integral hcont hreflect]
  rw [Polynomial.askeyWilsonPairing_def]
  simp only [Polynomial.eval_one, mul_one]
  change Complex.I * (2 * ∫ θ in (0 : ℝ)..Real.pi, G θ) =
    (4 * (Real.pi : ℂ) * Complex.I) * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, G θ)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- The parameter-dependent scalar that normalizes the four-parameter contour density. -/
noncomputable def awMomentNormalization (q : ℝ) (a b c d : ℂ) : ℂ :=
  (qPochhammer q q * (qPochhammer q (a*b) * qPochhammer q (a*c) * qPochhammer q (a*d) *
    qPochhammer q (b*c) * qPochhammer q (b*d) * qPochhammer q (c*d))) /
    ((4 * (Real.pi : ℂ) * Complex.I) * qPochhammer q (a*b*c*d))

private theorem norm_mul_lt_one_of_norm_lt_one {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x*y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy.le).trans_lt hx

theorem circleIntegral_awMomentWeight_monomial {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {a b c d : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (n : ℕ) :
    awMomentNormalization q a b c d *
      circleIntegral (awMomentWeight (qPochhammer q) ![a,b,c,d]
        (fun z => (Polynomial.askeyWilsonMonomial a (q : ℂ) n).eval ((z+z⁻¹)/2))) 0 1 =
      TauCeti.qPochhammer (a*b) (q : ℂ) n * TauCeti.qPochhammer (a*c) (q : ℂ) n *
        TauCeti.qPochhammer (a*d) (q : ℂ) n / TauCeti.qPochhammer (a*b*c*d) (q : ℂ) n := by
  let a' := a * (q : ℂ)^n
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq.le] using hq₁
  have ha' : ‖a'‖ < 1 := by
    rw [show a' = a * (q : ℂ)^n from rfl, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hqnorm.le)).trans_lt ha
  rw [circleIntegral_awMomentWeight_eq_pairing hq.le hq₁ ha hb hc hd,
    askeyWilsonPairing_monomial_eq_shift hq.le hq₁ ha hb,
    askeyWilsonPairing_one_value hq hq₁ ha' hb hc hd]
  have hP (w : ℂ) (hw : ‖w‖ < 1) := qPochhammer_ne_zero_small hq.le hq₁ hw
  have hF (w : ℂ) :
      qPochhammer q w = TauCeti.qPochhammer w (q : ℂ) n * qPochhammer q (w*(q : ℂ)^n) := by
    simp only [qPochhammer_eq_qPochhammerInf hq.le hq₁]
    exact TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm w n
  have hFab : qPochhammer q (a*b) = TauCeti.qPochhammer (a*b) (q : ℂ) n * qPochhammer q (a'*b) := by
    rw [hF (a*b), show (a*b)*(q : ℂ)^n = a'*b by dsimp [a']; ring]
  have hFac : qPochhammer q (a*c) = TauCeti.qPochhammer (a*c) (q : ℂ) n * qPochhammer q (a'*c) := by
    rw [hF (a*c), show (a*c)*(q : ℂ)^n = a'*c by dsimp [a']; ring]
  have hFad : qPochhammer q (a*d) = TauCeti.qPochhammer (a*d) (q : ℂ) n * qPochhammer q (a'*d) := by
    rw [hF (a*d), show (a*d)*(q : ℂ)^n = a'*d by dsimp [a']; ring]
  have hFx : qPochhammer q (a*b*c*d) = TauCeti.qPochhammer (a*b*c*d) (q : ℂ) n *
      qPochhammer q (a'*b*c*d) := by
    rw [hF (a*b*c*d), show (a*b*c*d)*(q : ℂ)^n = a'*b*c*d by dsimp [a']; ring]
  have hX := hP (a*b*c*d) (norm_mul_lt_one_of_norm_lt_one
    (norm_mul_lt_one_of_norm_lt_one (norm_mul_lt_one_of_norm_lt_one ha hb) hc) hd)
  have hX₁ : TauCeti.qPochhammer (a*b*c*d) (q : ℂ) n ≠ 0 :=
    left_ne_zero_of_mul (hFx ▸ hX)
  have hX₂ : qPochhammer q (a'*b*c*d) ≠ 0 := right_ne_zero_of_mul (hFx ▸ hX)
  have hab := hP (a'*b) (norm_mul_lt_one_of_norm_lt_one ha' hb)
  have hac := hP (a'*c) (norm_mul_lt_one_of_norm_lt_one ha' hc)
  have had := hP (a'*d) (norm_mul_lt_one_of_norm_lt_one ha' hd)
  have hbc := hP (b*c) (norm_mul_lt_one_of_norm_lt_one hb hc)
  have hbd := hP (b*d) (norm_mul_lt_one_of_norm_lt_one hb hd)
  have hcd := hP (c*d) (norm_mul_lt_one_of_norm_lt_one hc hd)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hqP := hP (q : ℂ) hqnorm
  unfold awMomentNormalization
  rw [hFab, hFac, hFad, hFx]
  change _ * ((4 * (Real.pi : ℂ) * Complex.I) *
    (qPochhammer q (a'*b*c*d) / (qPochhammer q (a'*b) * qPochhammer q (a'*c) *
      qPochhammer q (a'*d) * qPochhammer q (b*c) * qPochhammer q (b*d) * qPochhammer q (c*d)) *
      (qPochhammer q q)⁻¹)) = _
  field_simp [hπ, hqP, hX₁, hX₂, hab, hac, had, hbc, hbd, hcd, Complex.I_ne_zero]
  ring_nf
  simp only [mul_comm b a']
  calc
    _ = (qPochhammer q (a'*b) * (qPochhammer q (a'*b))⁻¹) *
        (qPochhammer q (a'*b*c*d) * (qPochhammer q (a'*b*c*d))⁻¹) *
        (TauCeti.qPochhammer (a*b) (q : ℂ) n * TauCeti.qPochhammer (a*c) (q : ℂ) n *
          TauCeti.qPochhammer (a*d) (q : ℂ) n) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hab, mul_inv_cancel₀ hX₂, one_mul, one_mul]

noncomputable def awCircleMoment (q : ℝ) (a b c d : ℂ) (g : ℂ → ℂ) : ℂ :=
  awMomentNormalization q a b c d * circleIntegral (awMomentWeight (qPochhammer q) ![a,b,c,d] g) 0 1

theorem awCircleMoment_basis {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (R : BoundaryRoots)
    (t c d : ℂ) (ha : ‖(R.A : ℂ)*t‖ < 1) (hb : ‖(R.B : ℂ)*t‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (n : ℕ) :
    awCircleMoment q ((R.A : ℂ)*t) ((R.B : ℂ)*t) c d (fun z => awMomentBasis q R t z n) =
      TauCeti.qPochhammer ((R.A : ℂ)*t*c) (q : ℂ) n *
        TauCeti.qPochhammer ((R.A : ℂ)*t*d) (q : ℂ) n /
        TauCeti.qPochhammer ((R.A : ℂ)*t*((R.B : ℂ)*t)*c*d) (q : ℂ) n := by
  let a := (R.A : ℂ)*t
  let b := (R.B : ℂ)*t
  let P := Polynomial.askeyWilsonMonomial a (q : ℂ) n
  let u := TauCeti.qPochhammer (a*b) (q : ℂ) n
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq.le] using hq₁
  have hu : u ≠ 0 := by
    have hp := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm
      (norm_mul_lt_one_of_norm_lt_one ha hb)
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm _ n] at hp
    exact left_ne_zero_of_mul hp
  have hAB : (R.A : ℂ)*R.B*t^2 = a*b := by dsimp [a,b]; ring
  have he : EqOn (awMomentWeight (qPochhammer q) ![a,b,c,d] (fun z => awMomentBasis q R t z n))
      (fun z => u⁻¹ * awMomentWeight (qPochhammer q) ![a,b,c,d] (fun z => P.eval ((z+z⁻¹)/2)) z)
      (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    have hz₀ : z ≠ 0 := by
      intro h
      simp [h] at hz
    unfold awMomentWeight awMomentBasis
    dsimp only
    rw [hAB, show P.eval ((z+z⁻¹)/2) = _ from
      Polynomial.eval_askeyWilsonMonomial_joukowsky a (q : ℂ) n hz₀]
    rw [show a * z⁻¹ = (R.A : ℂ)*t/z from (div_eq_mul_inv a z).symm]
    change _ / u * _ / _ = u⁻¹ * (_ * _ / _)
    simp only [div_eq_mul_inv]
    ring
  change awCircleMoment q a b c d _ = _
  unfold awCircleMoment
  rw [circleIntegral.integral_congr zero_le_one he, circleIntegral.integral_const_mul, ← mul_left_comm]
  rw [circleIntegral_awMomentWeight_monomial hq hq₁ ha hb hc hd]
  change u⁻¹ * (u * _ * _ / _) = _
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

theorem awCircleMoment_basis_initial {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (R : BoundaryRoots)
    (t : ℂ) (ht : t ≠ 0) (ha : ‖(R.A : ℂ)*t‖ < 1) (hb : ‖(R.B : ℂ)*t‖ < 1)
    (hc : ‖(R.C : ℂ)/t‖ < 1) (hd : ‖(R.D : ℂ)/t‖ < 1) (n : ℕ) :
    awCircleMoment q ((R.A : ℂ)*t) ((R.B : ℂ)*t) ((R.C : ℂ)/t) ((R.D : ℂ)/t)
      (fun z => awMomentBasis q R t z n) = awMomentBoundary q R n := by
  rw [awCircleMoment_basis hq hq₁ R t _ _ ha hb hc hd, awMomentBoundary]
  rw [show (R.A : ℂ)*t*((R.C : ℂ)/t) = (R.A : ℂ)*R.C by field_simp,
    show (R.A : ℂ)*t*((R.D : ℂ)/t) = (R.A : ℂ)*R.D by field_simp,
    show (R.A : ℂ)*t*((R.B : ℂ)*t)*((R.C : ℂ)/t)*((R.D : ℂ)/t) =
      (R.A : ℂ)*R.B*R.C*R.D by field_simp]

theorem awCircleMoment_basis_transition {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (R : BoundaryRoots) (s t x : ℂ) (ht : t ≠ 0) (hx : x ≠ 0)
    (ha : ‖(R.A : ℂ)*t‖ < 1) (hb : ‖(R.B : ℂ)*t‖ < 1)
    (hc : ‖s*x/t‖ < 1) (hd : ‖s/(t*x)‖ < 1) (n : ℕ) :
    awCircleMoment q ((R.A : ℂ)*t) ((R.B : ℂ)*t) (s*x/t) (s/(t*x))
      (fun z => awMomentBasis q R t z n) = awMomentBasis q R s x n := by
  rw [awCircleMoment_basis hq hq₁ R t _ _ ha hb hc hd, awMomentBasis]
  rw [show (R.A : ℂ)*t*(s*x/t) = (R.A : ℂ)*s*x by field_simp,
    show (R.A : ℂ)*t*(s/(t*x)) = (R.A : ℂ)*s/x by field_simp,
    show (R.A : ℂ)*t*((R.B : ℂ)*t)*(s*x/t)*(s/(t*x)) =
      (R.A : ℂ)*R.B*s^2 by field_simp]

private theorem awCircleMoment_congr {q : ℝ} {a b c d : ℂ}
    {g h : ℂ → ℂ} (he : EqOn g h (Metric.sphere (0 : ℂ) 1)) :
    awCircleMoment q a b c d g = awCircleMoment q a b c d h := by
  unfold awCircleMoment
  apply congrArg (awMomentNormalization q a b c d * ·)
  apply circleIntegral.integral_congr zero_le_one
  intro z hz
  unfold awMomentWeight
  rw [he hz]

private theorem awMomentWeight_continuousOn_sphere {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {p : Fin 4 → ℂ} (hp : ∀ i, ‖p i‖ < 1) {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (awMomentWeight (qPochhammer q) p g) (Metric.sphere (0 : ℂ) 1) := by
  apply continuousOn_awMomentWeight hq hq₁ p (isCompact_sphere _ _) hg
  apply Set.disjoint_left.mpr
  intro z hz hpoles
  have hz1 : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  rcases hpoles with he | hi | he
  · simp [he] at hz1
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hi
    exact ((norm_le_of_mem_qPoleString hq hq₁ hi).trans_lt (hp i)).ne hz1
  · obtain ⟨i,w,⟨hw,hw₀⟩,rfl⟩ := mem_iUnion.mp he
    rw [norm_inv, inv_eq_one] at hz1
    exact ((norm_le_of_mem_qPoleString hq hq₁ hw).trans_lt (hp i)).ne hz1

private theorem awCircleMoment_linear {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (x y : ℂ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    awCircleMoment q a b c d (fun z => x * f z + y * g z) =
      x * awCircleMoment q a b c d f + y * awCircleMoment q a b c d g := by
  let p : Fin 4 → ℂ := ![a,b,c,d]
  have hp (j : Fin 4) : ‖p j‖ < 1 := by
    fin_cases j
    exacts [ha,hb,hc,hd]
  have hF := awMomentWeight_continuousOn_sphere hq hq₁ hp hf
  have hG := awMomentWeight_continuousOn_sphere hq hq₁ hp hg
  have he : awMomentWeight (qPochhammer q) p (fun z => x * f z + y * g z) = fun z =>
      x * awMomentWeight (qPochhammer q) p f z + y * awMomentWeight (qPochhammer q) p g z := by
    funext z
    unfold awMomentWeight
    simp only [div_eq_mul_inv]
    ring
  unfold awCircleMoment
  change awMomentNormalization q a b c d * circleIntegral _ 0 1 = _
  rw [he, circleIntegral.integral_add ((hF.const_mul x).circleIntegrable zero_le_one)
    ((hG.const_mul y).circleIntegrable zero_le_one),
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  ring

private theorem awCircleMoment_tiltOperator {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (R : BoundaryRoots) (t : ℂ) {F : ℂ → ℕ → ℂ}
    (hF : ∀ n, ContinuousOn (fun z => F z n) (Metric.sphere (0 : ℂ) 1)) (n : ℕ) :
    awCircleMoment q a b c d (fun z => awMomentTiltOperator q R t (F z) n) =
      awMomentTiltOperator q R t (fun n => awCircleMoment q a b c d (fun z => F z n)) n := by
  unfold awMomentTiltOperator
  exact awCircleMoment_linear hq hq₁ ha hb hc hd _ _ (hF n) (hF (n+1))

theorem awCircleMoment_eigenvalue_pow_basis {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {a b c d : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    {R : BoundaryRoots} (hA : R.A ≠ 0) (t : ℂ) (ht : (R.A : ℂ)*R.B*t^2 ∉ qCollision q)
    (m n : ℕ) :
    awCircleMoment q a b c d (fun z => awEigenvalue t z ^ m * awMomentBasis q R t z n) =
      (awMomentTiltOperator q R t)^[m] (fun n =>
        awCircleMoment q a b c d (fun z => awMomentBasis q R t z n)) n := by
  have hz (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z ≠ 0 := fun he => by simp [he] at hz
  have hId : ContinuousOn (fun z : ℂ => z) (Metric.sphere (0 : ℂ) 1) := continuousOn_id
  have hΛ : ContinuousOn (awEigenvalue t) (Metric.sphere (0 : ℂ) 1) := by
    unfold awEigenvalue
    exact (continuousOn_const.fun_add (continuousOn_const.fun_mul hId)).fun_mul
      (continuousOn_const.fun_add (continuousOn_const.div₀ hId hz))
  have hΦ (n : ℕ) : ContinuousOn (fun z => awMomentBasis q R t z n) (Metric.sphere (0 : ℂ) 1) := by
    unfold awMomentBasis
    simp only [TauCeti.qPochhammer]
    have hf : ContinuousOn (fun z : ℂ => (R.A : ℂ)*t*z) (Metric.sphere 0 1) :=
      continuousOn_const.fun_mul hId
    have hg : ContinuousOn (fun z : ℂ => (R.A : ℂ)*t/z) (Metric.sphere 0 1) :=
      continuousOn_const.div₀ hId hz
    apply ContinuousOn.div_const
    apply ContinuousOn.fun_mul
    · exact continuousOn_finsetProd _ fun k _ => continuousOn_const.fun_sub (hf.mul_const _)
    · exact continuousOn_finsetProd _ fun k _ => continuousOn_const.fun_sub (hg.mul_const _)
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have he : EqOn (fun z => awEigenvalue t z ^ (m+1) * awMomentBasis q R t z n)
        (fun z => awMomentTiltOperator q R t (fun j =>
          awEigenvalue t z ^ m * awMomentBasis q R t z j) n) (Metric.sphere 0 1) := by
      intro z hzo
      simp only [pow_succ, mul_assoc]
      rw [← awMomentTiltOperator_basis hq.ne' hq₁.ne hA t z (hz z hzo) ht]
      unfold awMomentTiltOperator
      ring
    rw [awCircleMoment_congr he, awCircleMoment_tiltOperator hq.le hq₁ ha hb hc hd R t
      (F := fun z j => awEigenvalue t z ^ m * awMomentBasis q R t z j)
      (fun j => (hΛ.pow m).fun_mul (hΦ j)), Function.iterate_succ_apply']
    simp_rw [ih]

end KPZJT
