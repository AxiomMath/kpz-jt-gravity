import KPZJT.Proofs.FiniteAWApproximation
import KPZJT.Proofs.FiniteAWPoleSets
import KPZJT.Proofs.FiniteAWFinitePoles
import KPZJT.Proofs.FiniteAWWeight

open Set
open scoped BigOperators Topology

namespace KPZJT

private theorem quartet_pair_avoidance (q : ℝ) (a b c d : ℂ)
    (ha : a^2 ∉ qCollision q) (hb : b^2 ∉ qCollision q)
    (hc : c^2 ∉ qCollision q) (hd : d^2 ∉ qCollision q)
    (hab : a*b ∉ qCollision q) (hac : a*c ∉ qCollision q)
    (had : a*d ∉ qCollision q) (hbc : b*c ∉ qCollision q)
    (hbd : b*d ∉ qCollision q) (hcd : c*d ∉ qCollision q) :
    ∀ i j : Fin 4, (![a,b,c,d] : Fin 4 → ℂ) i * ![a,b,c,d] j ∉ qCollision q := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact sq a ▸ ha
  · exact hab
  · exact hac
  · exact had
  · exact mul_comm a b ▸ hab
  · exact sq b ▸ hb
  · exact hbc
  · exact hbd
  · exact mul_comm a c ▸ hac
  · exact mul_comm b c ▸ hbc
  · exact sq c ▸ hc
  · exact hcd
  · exact mul_comm a d ▸ had
  · exact mul_comm b d ▸ hbd
  · exact mul_comm c d ▸ hcd
  · exact sq d ▸ hd

theorem awFirstQuartet_regular {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} (hR : physicalRoots q R) (ha : awRegularRoots q R)
    (ht : awRegularTilts q R t) :
    ∀ i j : Fin 4,
      (![R.A*t 0,R.B*t 0,R.C/t 0,R.D/t 0] : Fin 4 → ℂ) i *
        ![R.A*t 0,R.B*t 0,R.C/t 0,R.D/t 0] j ∉ qCollision q := by
  obtain ⟨h₀, _, hC, hD, hCD, hRtilt⟩ := ht
  obtain ⟨hA, hB, hAB⟩ := hRtilt 0
  have hsmall {z : ℂ} (hz : ‖z‖ < 1) : z ∉ qCollision q := fun hz' =>
    (one_le_re_of_mem_qCollision hR.1 hR.2.1 hz').not_gt
      ((Complex.re_le_norm z).trans_lt hz)
  have hneg {x : ℝ} (hx : x ≤ 0) : (x : ℂ) ∉ qCollision q :=
    fun H => (one_le_re_of_mem_qCollision hR.1 hR.2.1 H).not_gt
      (by simpa only [Complex.ofReal_re] using hx.trans_lt zero_lt_one)
  have hnormB : ‖(R.B : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonpos hR.2.2.2.2.2.1]
    linarith [hR.2.2.2.2.1]
  have hnormD : ‖(R.D : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonpos hR.2.2.2.2.2.2.2]
    linarith [hR.2.2.2.2.2.2.1]
  have hB'D' : (R.B : ℂ)*R.D ∉ qCollision q := by
    apply hsmall
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hnormD.le).trans_lt hnormB
  have hA'D' : (R.A : ℂ)*R.D ∉ qCollision q := by
    rw [← Complex.ofReal_mul]
    exact hneg (mul_nonpos_of_nonneg_of_nonpos hR.2.2.1 hR.2.2.2.2.2.2.2)
  have hB'C' : (R.B : ℂ)*R.C ∉ qCollision q := by
    rw [← Complex.ofReal_mul]
    exact hneg (mul_nonpos_of_nonpos_of_nonneg hR.2.2.2.2.2.1 hR.2.2.2.1)
  have ht₀ := h₀ 0
  apply quartet_pair_avoidance
  · simpa only [mul_pow] using hA
  · simpa only [mul_pow] using hB
  · simpa only [div_pow] using hC
  · simpa only [div_pow] using hD
  · convert hAB using 1 <;> ring
  · rw [show (R.A : ℂ)*t 0*((R.C : ℂ)/t 0) = (R.A : ℂ)*R.C by field_simp]
    exact ha.2.2.1
  · rw [show (R.A : ℂ)*t 0*((R.D : ℂ)/t 0) = (R.A : ℂ)*R.D by field_simp]
    exact hA'D'
  · rw [show (R.B : ℂ)*t 0*((R.C : ℂ)/t 0) = (R.B : ℂ)*R.C by field_simp]
    exact hB'C'
  · rw [show (R.B : ℂ)*t 0*((R.D : ℂ)/t 0) = (R.B : ℂ)*R.D by field_simp]
    exact hB'D'
  · simpa only [div_mul_div_comm, ← pow_two] using hCD

private theorem aw_nocollision_mul {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a z : ℂ} (hz : z ∉ qReciprocalString q a) : a*z ∉ qCollision q := by
  intro h
  obtain ⟨n,hn,he⟩ := (qPochhammer_eq_zero_iff_factor hq hq₁ _).mp
    ((qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ _).mpr h)
  have hmul : (a * (q : ℂ)^n) * z = 1 := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using he
  exact hz ⟨a * (q : ℂ)^n, ⟨mul_pow_mem_qPoleString a hn,
    fun hz => by
      rw [mem_singleton_iff.mp hz,zero_mul] at hmul
      exact zero_ne_one hmul⟩, inv_eq_of_mul_eq_one_right hmul⟩

private theorem aw_nocollision_div {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a z : ℂ} (hz₀ : z ≠ 0) (hz : z ∉ qPoleString q a) : a/z ∉ qCollision q := by
  intro h
  obtain ⟨n,hn,he⟩ := (qPochhammer_eq_zero_iff_factor hq hq₁ _).mp
    ((qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ _).mpr h)
  have hh : (a * (q : ℂ)^n) / z = 1 := by simpa only [div_mul_eq_mul_div] using he
  exact hz (qPoleString_mem_iff.mpr ⟨n,hn,by
    simpa only [one_mul] using ((div_eq_iff hz₀).mp hh).symm⟩)

private theorem aw_square_collision_factor {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) {w : ℂ}
    (hw : w^2 ∈ qCollision q) :
    ∃ n : ℕ, (Real.sqrt q ≠ 0 ∨ n = 0) ∧
      (w * (Real.sqrt q : ℂ)^n = 1 ∨ w * (Real.sqrt q : ℂ)^n = -1) := by
  obtain ⟨n,hn,he⟩ := (qPochhammer_eq_zero_iff_factor hq hq₁ _).mp
    ((qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ _).mpr hw)
  have hq' : (Real.sqrt q : ℂ)^2 = q := by exact_mod_cast Real.sq_sqrt hq
  have hh : (w * (Real.sqrt q : ℂ)^n)^2 = (1 : ℂ)^2 := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, hq', he, one_pow]
  exact ⟨n,hn.imp (fun h => (Real.sqrt_pos.mpr (lt_of_le_of_ne hq (Ne.symm h))).ne') id,
    sq_eq_sq_iff_eq_or_eq_neg.mp hh⟩

private theorem aw_nocollision_mul_sq {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {s z : ℂ} (hz : z ∉ qReciprocalString (Real.sqrt q) s)
    (hz' : z ∉ qReciprocalString (Real.sqrt q) (-s)) : (s*z)^2 ∉ qCollision q := by
  intro h
  obtain ⟨n,hn,he|he⟩ := aw_square_collision_factor hq hq₁ h
  · have hmul : (s * (Real.sqrt q : ℂ)^n) * z = 1 := by simpa only [mul_assoc, mul_left_comm, mul_comm] using he
    exact hz ⟨_, ⟨mul_pow_mem_qPoleString s hn, fun h => by
      rw [mem_singleton_iff.mp h,zero_mul] at hmul
      exact zero_ne_one hmul⟩, inv_eq_of_mul_eq_one_right hmul⟩
  · have hmul : (-s * (Real.sqrt q : ℂ)^n) * z = 1 := by
      calc
        _ = -((s*z) * (Real.sqrt q : ℂ)^n) := by ring
        _ = 1 := by rw [he,neg_neg]
    exact hz' ⟨_, ⟨mul_pow_mem_qPoleString (-s) hn, fun h => by
      rw [mem_singleton_iff.mp h,zero_mul] at hmul
      exact zero_ne_one hmul⟩, inv_eq_of_mul_eq_one_right hmul⟩

private theorem aw_nocollision_div_sq {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {s z : ℂ} (hz₀ : z ≠ 0) (hz : z ∉ qPoleString (Real.sqrt q) s)
    (hz' : z ∉ qPoleString (Real.sqrt q) (-s)) : (s/z)^2 ∉ qCollision q := by
  intro h
  obtain ⟨n,hn,he|he⟩ := aw_square_collision_factor hq hq₁ h
  · have hh : (s * (Real.sqrt q : ℂ)^n) / z = 1 := by simpa only [div_mul_eq_mul_div] using he
    exact hz (qPoleString_mem_iff.mpr ⟨n,hn,by
      simpa only [one_mul] using ((div_eq_iff hz₀).mp hh).symm⟩)
  · have hh : ((-s) * (Real.sqrt q : ℂ)^n) / z = 1 := by
      rw [neg_mul, neg_div, ← div_mul_eq_mul_div, he, neg_neg]
    exact hz' (qPoleString_mem_iff.mpr ⟨n,hn,by
      simpa only [one_mul] using ((div_eq_iff hz₀).mp hh).symm⟩)

noncomputable def awNextQuartet {d : ℕ} (R : BoundaryRoots) (t : Fin (d+1) → ℂ)
    (i : Fin d) (z : ℂ) : Fin 4 → ℂ :=
  let s := t i.castSucc / t i.succ
  ![R.A * t i.succ, R.B * t i.succ, s*z, s/z]

theorem awNextQuartet_regular {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} (hR : physicalRoots q R) (ht : awRegularTilts q R t)
    (i : Fin d) {z : ℂ} (hz₀ : z ≠ 0)
    (hIA : z ∉ qPoleString q ((R.A : ℂ)*t i.castSucc))
    (hIB : z ∉ qPoleString q ((R.B : ℂ)*t i.castSucc))
    (hEA : z ∉ qReciprocalString q ((R.A : ℂ)*t i.castSucc))
    (hEB : z ∉ qReciprocalString q ((R.B : ℂ)*t i.castSucc))
    (hV : z ∉ awAvoidance q t i.castSucc) :
    ∀ j k : Fin 4,
      awNextQuartet R t i z j * awNextQuartet R t i z k ∉ qCollision q := by
  let a : ℂ := ↑R.A * t i.succ
  let b : ℂ := ↑R.B * t i.succ
  let s := t i.castSucc / t i.succ
  have hs (x : ℂ) : (x * t i.succ) * s = x * t i.castSucc := by
    dsimp only [s]
    field_simp [ht.1 i.succ]
  have hV' :
    z ∉ qReciprocalString (Real.sqrt q) s ∪ qReciprocalString (Real.sqrt q) (-s) ∪
      (qPoleString (Real.sqrt q) s ∪ qPoleString (Real.sqrt q) (-s)) := by
    rw [← awAvoidance_as_strings hR.1 ht.1]
    exact hV
  obtain ⟨hA,hB,hAB⟩ := ht.2.2.2.2.2 i.succ
  change ∀ j k : Fin 4, (![a,b,s*z,s/z] : Fin 4 → ℂ) j * ![a,b,s*z,s/z] k ∉ qCollision q
  apply quartet_pair_avoidance
  · simpa only [a,mul_pow] using hA
  · simpa only [b,mul_pow] using hB
  · exact aw_nocollision_mul_sq hR.1 hR.2.1
      (fun h => hV' (Or.inl (Or.inl h))) (fun h => hV' (Or.inl (Or.inr h)))
  · exact aw_nocollision_div_sq hR.1 hR.2.1 hz₀
      (fun h => hV' (Or.inr (Or.inl h))) (fun h => hV' (Or.inr (Or.inr h)))
  · dsimp only [a,b]
    convert hAB using 1 <;> ring
  · rw [← mul_assoc, hs]
    exact aw_nocollision_mul hR.1 hR.2.1 hEA
  · rw [← mul_div_assoc, hs]
    exact aw_nocollision_div hR.1 hR.2.1 hz₀ hIA
  · rw [← mul_assoc, hs]
    exact aw_nocollision_mul hR.1 hR.2.1 hEB
  · rw [← mul_div_assoc, hs]
    exact aw_nocollision_div hR.1 hR.2.1 hz₀ hIB
  · rw [show s*z*(s/z) = s^2 by field_simp]
    simpa only [s,div_pow] using ht.2.1 i

theorem awQuartet_pair {d : ℕ} (R : BoundaryRoots) (t : Fin (d+1) → ℂ)
    (C : AWFamily (d+1)) (i : Fin (d+1)) (p : Fin i.val → ℝ) :
    awQuartet R t C i p 0 = (R.A : ℂ)*t i ∧ awQuartet R t C i p 1 = (R.B : ℂ)*t i := by
  by_cases h : i.val = 0
  · rw [awQuartet, dite_eq_left h]
    exact ⟨rfl,rfl⟩
  · rw [awQuartet, dite_eq_right h]
    exact ⟨rfl,rfl⟩

theorem AWAdmissible.quartet_regular {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)}
    (hC : AWAdmissible q R t C) (hR : physicalRoots q R) (ha : awRegularRoots q R)
    (ht : awRegularTilts q R t) (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) :
    ∀ j k, awQuartet R t C i p j * awQuartet R t C i p k ∉ qCollision q := by
  refine Fin.cases ?_ (fun i => ?_) i p hp
  · intro p hp
    exact awFirstQuartet_regular hR ha ht
  · intro p hp
    let p' : Fin i.castSucc.val → ℝ := fun j => p ⟨j.val, by
      have hj := j.isLt
      change j.val < i.val at hj
      change j.val < i.val + 1
      omega⟩
    let θ : ℝ := p ⟨i.val,by simp⟩
    let z := C.γ i.castSucc p' θ
    have hpc : inUnitCube p' := fun j => hp ⟨j.val,by have hj := j.isLt; simpa using hj.trans (Nat.lt_succ_self i.val)⟩
    have hz : z ∈ awTrace C i.castSucc p' := ⟨θ,hp _,rfl⟩
    let a := awQuartet R t C i.castSucc p'
    obtain ⟨hA,hB⟩ := awQuartet_pair R t C i.castSucc p'
    have hoff := Set.disjoint_left.mp (hC.trace_disjoint_poles i.castSucc p' hpc) hz
    have hz₀ : z ≠ 0 := fun h => hoff (Or.inl h)
    have hIA : z ∉ qPoleString q ((R.A : ℂ)*t i.castSucc) := fun h =>
      hoff (Or.inr (Or.inl (mem_iUnion.mpr ⟨0,hA.symm ▸ h⟩)))
    have hIB : z ∉ qPoleString q ((R.B : ℂ)*t i.castSucc) := fun h =>
      hoff (Or.inr (Or.inl (mem_iUnion.mpr ⟨1,hB.symm ▸ h⟩)))
    have hEA : z ∉ qReciprocalString q ((R.A : ℂ)*t i.castSucc) := fun h =>
      hoff (Or.inr (Or.inr (mem_iUnion.mpr ⟨0,hA.symm ▸ h⟩)))
    have hEB : z ∉ qReciprocalString q ((R.B : ℂ)*t i.castSucc) := fun h =>
      hoff (Or.inr (Or.inr (mem_iUnion.mpr ⟨1,hB.symm ▸ h⟩)))
    obtain ⟨δ,hδ,hsep⟩ := hC.2.2.2.2.2
    have hV : z ∉ awAvoidance q t i.castSucc := fun h =>
      hδ.not_ge (by simpa only [dist_self] using hsep i.castSucc p' hpc z hz z (Or.inr h))
    have he : awQuartet R t C i.succ p = awNextQuartet R t i z := by
      rw [awQuartet, dite_eq_right (by simp : i.succ.val ≠ 0)]
      have hj : (⟨i.succ.val - 1,by have := i.isLt; omega⟩ : Fin (d+1)) = i.castSucc :=
        Fin.ext (by simp)
      simp only [awNextQuartet, ← div_mul_eq_mul_div, ← div_div]
      rfl
    rw [he]
    exact awNextQuartet_regular hR ht i hz₀ hIA hIB hEA hEB hV

theorem AWAdmissible.quartet_regular_of_winding {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)}
    (hC : AWAdmissible q R t C) (hq : 0 ≤ q) (hq₁ : q < 1)
    (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) :
    ∀ j k, awQuartet R t C i p j * awQuartet R t C i p k ∉ qCollision q := by
  intro j k hc
  let a := awQuartet R t C i p
  obtain ⟨n,hn,hprod⟩ := (qPochhammer_eq_zero_iff_factor hq hq₁ (a j*a k)).mp
    ((qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ (a j*a k)).mpr hc)
  let z := a j * (q : ℂ)^n
  have hprod' : z * a k = 1 := by simpa only [z,mul_assoc,mul_left_comm,mul_comm] using hprod
  have hak : a k ≠ 0 := fun h => by rw [h,mul_zero] at hprod'; exact zero_ne_one hprod'
  have hI : z ∈ awInteriorStrings q a :=
    mem_iUnion.mpr ⟨j,mul_pow_mem_qPoleString _ hn⟩
  have hE : z ∈ awExteriorStrings q a := by
    have hkap : a k ∈ qPoleString q (a k) := by
      simpa only [pow_zero,mul_one] using (mul_pow_mem_qPoleString (a k) (n := 0) (Or.inr rfl))
    refine mem_iUnion.mpr ⟨k,a k,⟨hkap,hak⟩,?_⟩
    exact inv_eq_of_mul_eq_one_left hprod'
  obtain ⟨_,_,_,_,_,_,hi,he⟩ := hC.2.2.2.2.1 i p hp
  exact one_ne_zero ((hi z hI).symm.trans (he z hE))

theorem AWAdmissible.pair_regular_of_winding {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)}
    (hC : AWAdmissible q R t C) (hq : 0 ≤ q) (hq₁ : q < 1) (i : Fin (d+1)) :
    (R.A : ℂ)*R.B*(t i)^2 ∉ qCollision q := by
  let p : Fin i.val → ℝ := fun _ => 0
  have hp : inUnitCube p := fun _ => left_mem_Icc.mpr zero_le_one
  have h := hC.quartet_regular_of_winding hq hq₁ i p hp 0 1
  obtain ⟨ha,hb⟩ := awQuartet_pair R t C i p
  rw [ha,hb] at h
  rw [show (R.A : ℂ)*R.B*(t i)^2 = (R.A : ℂ)*t i*((R.B : ℂ)*t i) by ring]
  exact h

end KPZJT
