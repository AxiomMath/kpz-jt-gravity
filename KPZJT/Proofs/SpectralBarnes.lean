module

public import KPZJT.Claims.SpectralContour
import KPZJT.Defs.SpectralDictionary
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Pi

public section

open Set MeasureTheory
open scoped BigOperators Topology

namespace KPZJT

@[expose] noncomputable def verticalBarnesFamily (n : ℕ) : BarnesContourFamily n where
  gamma _ s := Complex.I * (s.2 : ℂ)
  derivative _ _ := Complex.I
  measurable_gamma _ := by fun_prop
  measurable_derivative _ := measurable_const

private theorem verticalBarnesFamily_slice {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    (verticalBarnesFamily n).slice s i = fun r : ℝ => Complex.I * (r : ℂ) := rfl

theorem verticalBarnesFamily_point {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    (verticalBarnesFamily n).point s i = Complex.I * (s i : ℂ) := by
  rw [BarnesContourFamily.point]
  rfl

theorem verticalBarnesFamily_derivative {n : ℕ} (i : Fin n)
    (z : ({j : Fin n // j < i} → ℂ) × ℝ) :
    (verticalBarnesFamily n).derivative i z = Complex.I := rfl

private theorem verticalBarnesFamily_previous_re {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    ((verticalBarnesFamily n).previous s i).re = 0 := by
  rw [BarnesContourFamily.previous]
  split
  · rw [verticalBarnesFamily_point]
    simp [Complex.mul_re]
  · rfl

private theorem range_vertical : range (fun r : ℝ => Complex.I * (r : ℂ)) = {z | z.re = 0} := by
  ext z
  constructor
  · rintro ⟨r, rfl⟩
    simp [Complex.mul_re]
  · intro hz
    exact ⟨z.im, Complex.ext (by simpa [Complex.mul_re] using hz.symm) (by simp [Complex.mul_im])⟩

private theorem vertical_separator :
    IsBromwichSeparator (fun r : ℝ => Complex.I * (r : ℂ)) {z | z.re < 0} {z | 0 < z.re} := by
  let l : Set ℂ := {z | z.re < 0}
  let r : Set ℂ := {z | 0 < z.re}
  let U : Set ℂ := (range fun t : ℝ => Complex.I * (t : ℂ))ᶜ
  have hL : IsOpen l := isOpen_lt Complex.continuous_re continuous_const
  have hR : IsOpen r := isOpen_lt continuous_const Complex.continuous_re
  have hD : Disjoint l r := Set.disjoint_left.2 fun z hl hr =>
    lt_asymm (show z.re < 0 from hl) (show 0 < z.re from hr)
  have hU : l ∪ r = U := by
    unfold U
    rw [range_vertical]
    ext z
    change z.re < 0 ∨ 0 < z.re ↔ z.re ≠ 0
    exact ne_iff_lt_or_gt.symm
  have hLc : IsPreconnected l := (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear 0).isPreconnected
  have hRc : IsPreconnected r := (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0).isPreconnected
  have hml : (-1 : ℂ) ∈ l := by simp [l]
  have hmr : (1 : ℂ) ∈ r := by simp [r]
  have hls : l ⊆ U := hU ▸ subset_union_left
  have hrs : r ⊆ U := hU ▸ subset_union_right
  have hleft : l = connectedComponentIn U (-1 : ℂ) := by
    refine (hLc.subset_connectedComponentIn hml hls).antisymm ?_
    have hh := (isPreconnected_connectedComponentIn (x := (-1 : ℂ)) (F := U)).subset_or_subset hL hR hD
      (hU ▸ connectedComponentIn_subset U (-1 : ℂ))
    exact hh.resolve_right fun h => (Set.disjoint_left.1 hD hml)
      (h (mem_connectedComponentIn (hls hml)))
  have hright : r = connectedComponentIn U (1 : ℂ) := by
    refine (hRc.subset_connectedComponentIn hmr hrs).antisymm ?_
    have hh := (isPreconnected_connectedComponentIn (x := (1 : ℂ)) (F := U)).subset_or_subset hL hR hD
      (hU ▸ connectedComponentIn_subset U (1 : ℂ))
    exact hh.resolve_left fun h => (Set.disjoint_left.1 hD
      (h (mem_connectedComponentIn (hrs hmr)))) hmr
  refine ⟨by fun_prop, ?_, ?_, ?_, ⟨hU, hD, ⟨-1, hml, hleft⟩, ⟨1, hmr, hright⟩⟩, ?_⟩
  · intro x y h
    simpa [Complex.mul_im] using congrArg Complex.im h
  · intro a b _
    have hc : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    exact ⟨∅, fun _ _ _ _ _ _ _ _ => (contDiff_const.mul hc).contDiffOn⟩
  · exact ⟨1, zero_lt_one, 0, 0, fun _ _ => by simp, fun _ _ => by simp⟩
  · exact ⟨⟨0, fun y hy => by simpa using hy⟩, ⟨0, fun y hy => by simpa using hy⟩⟩

private theorem no_nonpositive_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z ∉ nonpositiveIntegers := by
  rintro ⟨n, rfl⟩
  simp at hz
  exact not_lt_of_ge (Nat.cast_nonneg n) hz

private theorem no_nonnegative_of_re_neg {z : ℂ} (hz : z.re < 0) :
    z ∉ nonnegativeIntegers := by
  rintro ⟨n, rfl⟩
  exact not_lt_of_ge (Nat.cast_nonneg n) (by simpa using hz)

private theorem verticalChamber_mono {d : ℕ} {p : BarnesParams (d+1)}
    (hp : verticalChamber p) : Monotone (fun i => (p.2.2 i).re) := by
  refine (Fin.strictMono_iff_lt_succ.2 fun i => ?_).monotone
  have hi := hp.2.2 i
  simpa [barnesDelta, sub_neg] using hi

private theorem verticalChamber_right_pos {d : ℕ} {p : BarnesParams (d+1)}
    (hp : verticalChamber p) (i : Fin (d+1)) : 0 < (2 * p.2.1 - p.2.2 i).re := by
  have hlast := hp.2.1
  have hle := verticalChamber_mono hp (Fin.le_last i)
  simp only [Complex.sub_re] at hlast ⊢
  linarith

theorem verticalChamber_sum_re_pos {d : ℕ} {p : BarnesParams (d+1)}
    (hp : verticalChamber p) : 0 < (p.1 + p.2.1).re := by
  have ha := hp.1
  have ht := verticalChamber_right_pos hp 0
  simp [Complex.mul_re, Complex.add_re, Complex.sub_re] at ha ht ⊢
  linarith

theorem verticalChamber_mem_barnesDomain {d : ℕ} {p : BarnesParams (d+1)}
    (hp : verticalChamber p) : p ∈ barnesDomain d :=
  ⟨no_nonpositive_of_re_pos hp.1, fun i => no_nonpositive_of_re_pos (verticalChamber_right_pos hp i),
    fun i => no_nonnegative_of_re_neg (hp.2.2 i), no_nonpositive_of_re_pos (verticalChamber_sum_re_pos hp)⟩

private theorem verticalChamber_margins {d : ℕ} {p : BarnesParams (d+1)}
    (hp : verticalChamber p) :
    ∃ η : ℝ, 0 < η ∧ η ≤ (2*p.1 + p.2.2 0).re ∧
      (∀ i, η ≤ (2*p.2.1-p.2.2 i).re) ∧ (∀ i, η ≤ -(barnesDelta p i).re) := by
  let f : Option (Fin (d+1) ⊕ Fin d) → ℝ
    | none => (2*p.1 + p.2.2 0).re
    | some (.inl i) => (2*p.2.1-p.2.2 i).re
    | some (.inr i) => -(barnesDelta p i).re
  have hf : ∀ i, 0 < f i := by
    intro i
    rcases i with _ | i
    · exact hp.1
    · rcases i with i | i
      · exact verticalChamber_right_pos hp i
      · exact neg_pos.mpr (hp.2.2 i)
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ f ⟨none, Finset.mem_univ _⟩
  exact ⟨f j, hf j, hmin none (Finset.mem_univ _), fun i => hmin (some (.inl i)) (Finset.mem_univ _),
    fun i => hmin (some (.inr i)) (Finset.mem_univ _)⟩

private theorem leftString_re_le {a z : ℂ} {x : ℝ} (ha : a.re ≤ x)
    (hz : z ∈ leftBarnesString a) : z.re ≤ x := by
  obtain ⟨n, rfl⟩ := hz
  simp [Complex.sub_re, Complex.mul_re]
  linarith only [ha, Nat.cast_nonneg (α := ℝ) n]

private theorem rightString_re_ge {a z : ℂ} {x : ℝ} (ha : x ≤ a.re)
    (hz : z ∈ rightBarnesString a) : x ≤ z.re := by
  obtain ⟨n, rfl⟩ := hz
  simp [Complex.add_re, Complex.mul_re]
  linarith only [ha, Nat.cast_nonneg (α := ℝ) n]

private theorem vertical_effective_left {d : ℕ} {p : BarnesParams (d+1)} {η : ℝ}
    (ha : η ≤ (2*p.1 + p.2.2 0).re) (hb : ∀ i, η ≤ (2*p.2.1-p.2.2 i).re)
    (hδ : ∀ i, η ≤ -(barnesDelta p i).re) (i : Fin (d+1)) {z w : ℂ} (hz : z.re = 0)
    (hw : w ∈ barnesEffectiveLeft p i z) : w.re ≤ -η := by
  rcases hw with hw | hw
  · unfold barnesLeftPoles at hw
    rcases hw with hw | hw
    · split at hw
      · rename_i hi
        let j : Fin d := ⟨i.val - 1, by omega⟩
        have hj := hδ j
        rcases hw with hw | hw
        · exact leftString_re_le (by
            change (barnesDelta p j + z).re ≤ -η
            rw [Complex.add_re, hz, add_zero]
            linarith only [hj]) hw
        · exact leftString_re_le (by
            change (barnesDelta p j - z).re ≤ -η
            rw [Complex.sub_re, hz, sub_zero]
            linarith only [hj]) hw
      · exact leftString_re_le (by
          rw [show -2 * p.1 - p.2.2 0 = -(2*p.1 + p.2.2 0) by ring, Complex.neg_re]
          exact neg_le_neg ha) hw
    · split at hw
      · exact leftString_re_le (by
          rw [← neg_sub, Complex.neg_re]
          exact neg_le_neg (hb _)) hw
      · exact (notMem_empty _ hw).elim
  · exact leftString_re_le (by
      rw [← neg_sub, Complex.neg_re]
      exact neg_le_neg (hb i)) hw.1

private theorem vertical_effective_right {d : ℕ} {p : BarnesParams (d+1)} {η : ℝ}
    (ha : η ≤ (2*p.1 + p.2.2 0).re) (hb : ∀ i, η ≤ (2*p.2.1-p.2.2 i).re)
    (hδ : ∀ i, η ≤ -(barnesDelta p i).re) (i : Fin (d+1)) {z w : ℂ} (hz : z.re = 0)
    (hw : w ∈ barnesEffectiveRight p i z) : η ≤ w.re := by
  rcases hw with hw | hw
  · unfold barnesRightPoles at hw
    rcases hw with hw | hw
    · split at hw
      · rename_i hi
        let j : Fin d := ⟨i.val - 1, by omega⟩
        have hj := hδ j
        rcases hw with hw | hw
        · exact rightString_re_ge (by
            change η ≤ (-barnesDelta p j + z).re
            rwa [Complex.add_re, Complex.neg_re, hz, add_zero]) hw
        · exact rightString_re_ge (by
            change η ≤ (-barnesDelta p j - z).re
            rwa [Complex.sub_re, Complex.neg_re, hz, sub_zero]) hw
      · exact rightString_re_ge ha hw
    · split at hw
      · exact rightString_re_ge (hb _) hw
      · exact (notMem_empty _ hw).elim
  · exact rightString_re_ge (hb i) hw.1

private theorem vertical_collision_bound {d : ℕ} {p : BarnesParams (d+1)}
    (hp : p ∈ barnesDomain d) {η : ℝ} (hb : ∀ i, η ≤ (2*p.2.1-p.2.2 i).re)
    (hδ : ∀ i, η ≤ -(barnesDelta p i).re) (i : Fin (d+1)) {w : ℂ}
    (hw : w ∈ barnesCollision p i) : η ≤ |w.re| := by
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val, hi⟩
    have hj : j.castSucc = i := by ext; rfl
    rw [← hj, barnesCollision_on_domain hp j] at hw
    rcases hw with (⟨n, rfl⟩ | ⟨n, rfl⟩) | hw
    · have h := hδ j
      simp only [Complex.sub_re, Complex.natCast_re]
      linarith only [h, Nat.cast_nonneg (α := ℝ) n,
        neg_le_abs ((barnesDelta p j).re - (n : ℝ))]
    · have h := hδ j
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re]
      linarith only [h, Nat.cast_nonneg (α := ℝ) n,
        le_abs_self (-(barnesDelta p j).re + (n : ℝ))]
    · split at hw
      · rcases hw with hw | hw
        · have h : w.re ≤ -η := leftString_re_le (by
            rw [← neg_sub, Complex.neg_re]
            exact neg_le_neg (hb j.castSucc)) hw
          simpa only [neg_neg] using (neg_le_neg h).trans (neg_le_abs _)
        · exact (rightString_re_ge (hb i) hw).trans (le_abs_self _)
      · exact (notMem_empty _ hw).elim
  · simp [barnesCollision, hi] at hw

private theorem vertical_avoids_gamma {d : ℕ} {p : BarnesParams (d+1)}
    (hp : verticalChamber p) (s : Fin (d+1) → ℝ) :
    avoidsBarnesGammaPoles p ((verticalBarnesFamily (d+1)).point s) := by
  unfold avoidsBarnesGammaPoles
  simp_rw [verticalBarnesFamily_point]
  refine ⟨fun a => no_nonpositive_of_re_pos ?_, fun a => no_nonpositive_of_re_pos ?_,
    fun i a b => no_nonpositive_of_re_pos ?_⟩
  · have h := hp.1
    cases a <;> simp [barnesSign, Complex.add_re, Complex.mul_re] at h ⊢ <;> linarith
  · have h := hp.2.1
    cases a <;> simp [barnesSign, Complex.add_re, Complex.sub_re, Complex.mul_re] at h ⊢ <;> linarith
  · have h := hp.2.2 i
    cases a <;> cases b <;>
      simp [barnesTransitionArg, barnesSign, Complex.add_re, Complex.mul_re, verticalBarnesFamily_point] <;>
      linarith

theorem verticalBarnesFamily_admissible {d : ℕ} (tau : Fin (d+1) → ℝ) (p : BarnesParams (d+1))
    (hp : verticalChamber p)
    (hIntegral : Integrable (barnesPullback tau p (verticalBarnesFamily (d+1))) volume) :
    BarnesAdmissible tau p (verticalBarnesFamily (d+1)) := by
  obtain ⟨η, hη, ha, hb, hδ⟩ := verticalChamber_margins hp
  have hdomain := verticalChamber_mem_barnesDomain hp
  refine ⟨?_, ?_, ?_, vertical_avoids_gamma hp, hIntegral⟩
  · intro s i
    have hprev := verticalBarnesFamily_previous_re s i
    rw [verticalBarnesFamily_slice]
    refine ⟨_, _, vertical_separator, ?_, ?_, ?_⟩
    · intro w hw
      exact (vertical_effective_left ha hb hδ i hprev hw).trans_lt (neg_neg_of_pos hη)
    · intro w hw
      exact hη.trans_le (vertical_effective_right ha hb hδ i hprev hw)
    · refine Set.disjoint_left.2 fun w hwr hwi => ?_
      rw [range_vertical] at hwr
      have hbound := vertical_collision_bound hdomain hb hδ i hwi
      have hre : w.re = 0 := hwr
      rw [hre, abs_zero] at hbound
      exact not_lt_of_ge hbound hη
  · intro s i r _
    rw [verticalBarnesFamily_slice]
    have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := by
      simpa using! Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := r)
    simpa [verticalBarnesFamily] using hd.const_mul Complex.I
  · intro T _ i
    refine ⟨η, hη, fun s _ w hw r => ?_⟩
    have hprev := verticalBarnesFamily_previous_re s i
    have hdist : |w.re| ≤ dist w ((verticalBarnesFamily (d+1)).slice s i r) := by
      rw [verticalBarnesFamily_slice, dist_eq_norm]
      simpa [Complex.sub_re, Complex.mul_re] using Complex.abs_re_le_norm (w - Complex.I * (r : ℂ))
    refine le_trans ?_ hdist
    rcases hw with (hw | hw) | hw
    · simpa only [neg_neg] using
        (neg_le_neg (vertical_effective_left ha hb hδ i hprev hw)).trans (neg_le_abs _)
    · exact (vertical_effective_right ha hb hδ i hprev hw).trans (le_abs_self _)
    · exact vertical_collision_bound hdomain hb hδ i hw

private theorem norm_Gamma_bound {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

private theorem reciprocalGamma_pair (w : ℂ) :
    reciprocalGamma w * reciprocalGamma (-w) =
      (-w) * (Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)) := by
  unfold reciprocalGamma
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-w), mul_left_comm,
    ← mul_inv, show -w + 1 = 1-w by ring, Complex.Gamma_mul_Gamma_one_sub, inv_div]

private theorem abs_sinh_le_exponential (x : ℝ) : |Real.sinh x| ≤ Real.exp |x| := by
  rw [Real.sinh_eq, abs_div, abs_of_pos (show (0 : ℝ) < 2 from two_pos)]
  have h1 := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs x)
  have h := abs_sub (Real.exp x) (Real.exp (-x))
  rw [abs_of_pos (Real.exp_pos x), abs_of_pos (Real.exp_pos (-x))] at h
  linarith

private theorem norm_reciprocalGamma_vertical_le (t : ℝ) :
    ‖reciprocalGamma (Complex.I * (t : ℂ)) * reciprocalGamma (-(Complex.I * (t : ℂ)))‖ ≤
      |t| * Real.exp (Real.pi * |t|) / Real.pi := by
  rw [reciprocalGamma_pair, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg Real.pi_pos.le]
  have harg : (Real.pi : ℂ) * (Complex.I * (t : ℂ)) =
      ((Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.sin_mul_I, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sinh,
    Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  simpa [abs_mul, abs_of_pos Real.pi_pos] using abs_sinh_le_exponential (Real.pi*t)

theorem verticalGaussian_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ =>
      Real.exp (-a*t^2) *
        ‖reciprocalGamma (Complex.I * (t : ℂ)) * reciprocalGamma (-(Complex.I * (t : ℂ)))‖) := by
  let C := (1 + Real.pi)^2 / (2*a)
  have hmajor : Integrable (fun t : ℝ => Real.exp C / Real.pi * Real.exp (-(a/2)*t^2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a/2)).const_mul _
  refine hmajor.mono' ?_ ?_
  · unfold reciprocalGamma
    have hg : Continuous (fun z : ℂ => (Complex.Gamma z)⁻¹) :=
      Complex.differentiable_one_div_Gamma.continuous
    have h1 : Continuous (fun t : ℝ => Complex.I * (t : ℂ)) := by fun_prop
    have h2 : Continuous (fun t : ℝ => -(Complex.I * (t : ℂ))) := by fun_prop
    have he : Continuous (fun t : ℝ => Real.exp (-a*t^2)) := by fun_prop
    exact (he.mul ((hg.comp h1).mul (hg.comp h2)).norm).aestronglyMeasurable
  · refine .of_forall fun t => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_reciprocalGamma_vertical_le t) (Real.exp_pos _).le).trans ?_
    have ht : |t| ≤ Real.exp |t| := (le_add_of_nonneg_right zero_le_one).trans
      (by linarith [Real.add_one_le_exp |t|])
    have hsq : |t|^2 = t^2 := sq_abs t
    have harg : -a*t^2 + (1 + Real.pi)*|t| ≤ C - (a/2)*t^2 := by
      dsimp [C]
      have h := sq_nonneg (a*|t|-(1+Real.pi))
      rw [sub_sq, mul_pow, hsq] at h
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < 2*a)]
      nlinarith only [h]
    have hp := mul_le_mul_of_nonneg_right ht (Real.exp_pos (Real.pi * |t|)).le
    calc
      Real.exp (-a*t^2) * (|t| * Real.exp (Real.pi*|t|) / Real.pi) ≤
        Real.exp (-a*t^2) * (Real.exp |t| * Real.exp (Real.pi*|t|) / Real.pi) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp Real.pi_pos.le) (Real.exp_pos _).le
      _ = Real.exp (-a*t^2 + (1+Real.pi)*|t|) / Real.pi := by
        rw [← Real.exp_add, ← mul_div_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (C-(a/2)*t^2) / Real.pi :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) Real.pi_pos.le
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

private theorem continuous_Gamma_pos_comp {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (hf : Continuous f) (hp : ∀ x, 0 < (f x).re) :
    Continuous fun x => Complex.Gamma (f x) := continuous_iff_continuousAt.2 fun x =>
  (Complex.continuousAt_Gamma _ fun n h =>
    no_nonpositive_of_re_pos (hp x) ⟨n, h.symm⟩).comp hf.continuousAt

theorem vertical_exponential_norm {d : ℕ}
    (tau lam : Fin (d+1) → ℝ) (lam' : Fin (d+1) → ℂ) :
    ‖Complex.exp ((∑ i, (tau i : ℂ) * (lam' i^2 + (Complex.I * (lam i : ℂ))^2)) / 4)‖ =
      Real.exp (((∑ i, (tau i : ℂ) * lam' i^2) / 4).re) *
        ∏ i, Real.exp (-(tau i / 4) * (lam i)^2) := by
  rw [Complex.norm_exp, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  simp only [Complex.re_sum, Finset.sum_div]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((Complex.I * (lam i : ℂ))^2).re = -(lam i)^2 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, neg_one_mul, Complex.neg_re, Complex.ofReal_re]
  have hdiv (z : ℂ) : (z / 4).re = z.re / 4 := by
    simpa only [Nat.cast_ofNat] using Complex.div_natCast_re z 4
  simp only [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, zero_mul, sub_zero, h]
  ring

theorem verticalBarnesFamily_integrable {d : ℕ} (tau : Fin (d+1) → ℝ)
    (hτ : ∀ i, 0 < tau i) (p : BarnesParams (d+1)) (hp : verticalChamber p) :
    Integrable (barnesPullback tau p (verticalBarnesFamily (d+1))) volume := by
  let W := fun (s : Fin (d+1) → ℝ) i => Complex.I * (s i : ℂ)
  let A := fun s a => p.1 + (p.2.2 0 + barnesSign a * W s 0) / 2
  let B := fun s a => p.2.1 - (p.2.2 (Fin.last d) + barnesSign a * W s (Fin.last d)) / 2
  let T := fun s i a b => barnesTransitionArg p (W s) i a b
  let α := (2*p.1 + p.2.2 0).re / 2
  let β := (2*p.2.1 - p.2.2 (Fin.last d)).re / 2
  let δ := fun i => -(barnesDelta p i).re / 2
  have ha (s a) : (A s a).re = α := by
    cases a <;> simp [A, α, W, barnesSign, Complex.add_re, Complex.mul_re] <;> ring
  have hb (s a) : (B s a).re = β := by
    cases a <;> simp [B, β, W, barnesSign, Complex.add_re, Complex.sub_re, Complex.mul_re] <;> ring
  have ht (s i a b) : (T s i a b).re = δ i := by
    cases a <;> cases b <;>
      simp [T, δ, W, barnesTransitionArg, barnesSign, Complex.add_re, Complex.mul_re]
  have hα : 0 < α := div_pos hp.1 two_pos
  have hβ : 0 < β := div_pos hp.2.1 two_pos
  have hδ (i) : 0 < δ i := div_pos (neg_pos.mpr (hp.2.2 i)) two_pos
  let E := fun s => Complex.exp ((∑ i, (tau i : ℂ) * (p.2.2 i^2 + W s i^2)) / 4)
  let D := Real.exp (((∑ i, (tau i : ℂ) * p.2.2 i^2) / 4).re)
  let F := fun i (t : ℝ) => Real.exp (-(tau i / 4)*t^2) *
    ‖reciprocalGamma (Complex.I * (t : ℂ)) * reciprocalGamma (-(Complex.I * (t : ℂ)))‖
  let GA := fun s => ∏ a : Bool, Complex.Gamma (A s a) * Complex.Gamma (B s a)
  let GT := fun s => ∏ i : Fin d, ∏ a : Bool, ∏ b : Bool, Complex.Gamma (T s i a b)
  let CA := ∏ _a : Bool, Real.Gamma α * Real.Gamma β
  let CT := ∏ i : Fin d, ∏ _a : Bool, ∏ _b : Bool, Real.Gamma (δ i)
  have hCA : 0 ≤ CA := Finset.prod_nonneg fun _ _ =>
    mul_nonneg (Real.Gamma_pos_of_pos hα).le (Real.Gamma_pos_of_pos hβ).le
  have hCT : 0 ≤ CT := Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => (Real.Gamma_pos_of_pos (hδ i)).le
  have he (s) : ‖E s‖ = D * ∏ i, Real.exp (-(tau i / 4) * (s i)^2) :=
    vertical_exponential_norm tau s p.2.2
  have hGA (s) : ‖GA s‖ ≤ CA := by
    simp only [GA, CA, norm_prod, norm_mul]
    refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun a _ => ?_
    apply mul_le_mul _ _ (norm_nonneg _) (Real.Gamma_pos_of_pos hα).le
    · exact (ha s a) ▸ norm_Gamma_bound (by rwa [ha])
    · exact (hb s a) ▸ norm_Gamma_bound (by rwa [hb])
  have hGT (s) : ‖GT s‖ ≤ CT := by
    simp only [GT, CT, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) fun a _ => ?_
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => ?_
    exact (ht s i a b) ▸ norm_Gamma_bound (by rw [ht]; exact hδ i)
  have hGI : Integrable (fun s : Fin (d+1) → ℝ => ∏ i, F i (s i)) volume :=
    Integrable.fintype_prod fun i => verticalGaussian_integrable (div_pos (hτ i) (by norm_num))
  have hpull (s) : barnesPullback tau p (verticalBarnesFamily (d+1)) s =
      E s * (∏ i, reciprocalGamma (W s i) * reciprocalGamma (-W s i)) *
        GA s * GT s * Complex.I^(d+1) := by
    rw [barnesPullback, barnesIntegrand,
      show (verticalBarnesFamily (d+1)).point s = W s from funext (verticalBarnesFamily_point s)]
    simp only [verticalBarnesFamily, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  refine (hGI.const_mul (D*CA*CT)).mono' ?_ ?_
  · have hW (i) : Continuous (fun s => W s i) := by dsimp [W]; fun_prop
    have haC (a) : Continuous (fun s => Complex.Gamma (A s a)) :=
      continuous_Gamma_pos_comp _ (by dsimp [A]; fun_prop) (fun s => (ha s a).symm ▸ hα)
    have hbC (a) : Continuous (fun s => Complex.Gamma (B s a)) :=
      continuous_Gamma_pos_comp _ (by dsimp [B]; fun_prop) (fun s => (hb s a).symm ▸ hβ)
    have htC (i a b) : Continuous (fun s => Complex.Gamma (T s i a b)) :=
      continuous_Gamma_pos_comp _ (by dsimp [T, barnesTransitionArg]; fun_prop)
        (fun s => (ht s i a b).symm ▸ hδ i)
    have hE : Continuous E := by dsimp [E]; fun_prop
    have hR : Continuous reciprocalGamma := Complex.differentiable_one_div_Gamma.continuous
    have hAG : Continuous GA := continuous_finsetProd _ fun a _ => (haC a).mul (hbC a)
    have hTG : Continuous GT := continuous_finsetProd _ fun i _ =>
      continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => htC i a b
    have hRG : Continuous (fun s => ∏ i, reciprocalGamma (W s i) * reciprocalGamma (-W s i)) :=
      continuous_finsetProd _ fun i _ => (hR.comp (hW i)).mul (hR.comp (hW i).neg)
    have hc : Continuous (fun s => E s *
        (∏ i, reciprocalGamma (W s i) * reciprocalGamma (-W s i)) *
        GA s * GT s * (Complex.I^(d+1))) := by fun_prop
    apply Continuous.aestronglyMeasurable
    rw [funext hpull]
    exact hc
  · refine .of_forall fun s => ?_
    have hnorm : ‖barnesPullback tau p (verticalBarnesFamily (d+1)) s‖ =
        D * (∏ i, F i (s i)) * ‖GA s‖ * ‖GT s‖ := by
      rw [hpull]
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, norm_mul, norm_mul, norm_mul, he, norm_prod,
        mul_assoc D, ← Finset.prod_mul_distrib]
    rw [hnorm]
    have hD : 0 ≤ D := (Real.exp_pos _).le
    have hF : 0 ≤ ∏ i, F i (s i) := Finset.prod_nonneg fun _ _ => mul_nonneg
      (Real.exp_pos _).le (norm_nonneg _)
    calc
      _ ≤ D * (∏ i, F i (s i)) * CA * CT :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hGA s) (mul_nonneg hD hF))
          (hGT s) (norm_nonneg _) (mul_nonneg (mul_nonneg hD hF) hCA)
      _ = _ := by ring

theorem verticalBarnesFamily_admissible_of_pos {d : ℕ} (tau : Fin (d+1) → ℝ)
    (hτ : ∀ i, 0 < tau i) (p : BarnesParams (d+1)) (hp : verticalChamber p) :
    BarnesAdmissible tau p (verticalBarnesFamily (d+1)) :=
  verticalBarnesFamily_admissible tau p hp (verticalBarnesFamily_integrable tau hτ p hp)

end KPZJT
