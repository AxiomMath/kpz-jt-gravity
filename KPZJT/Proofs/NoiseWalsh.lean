import KPZJT.Proofs.NoiseParseval
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T t R a b A B : ℝ} {r s : U} {Z Y : Field T}

theorem SquareBound.neg {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    (h : SquareBound u A) : SquareBound (fun k => -u k) A := by
  simpa only [SquareBound,norm_neg] using h

theorem SquareBound.mono {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    (h : SquareBound u A) (h' : A ≤ B) : SquareBound u B :=
  let ⟨z,hz,h⟩ := h
  ⟨z,hz,h.trans h'⟩

def walsh (hL : 0 < L) (a b : ℝ) (hZ : Predict Z) (p : U × U) :=
  (packet hL a b hZ p.1 p.2).total

theorem walsh_mem (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z) (r x : U) :
    walsh hL a b hZ (r,x) ∈ chaos T r := Band.total_mem _ hT.le

theorem packet_major (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z) (r x : U) :
    ∀ᵐ t, SquareBound (fun k => (packet hL a b hZ r x).hi.data k t)
      (((Real.sqrt L)⁻¹*‖Z‖)^2 * back T 0 r (pair L a b 0 x x) t) := by
  filter_upwards [ae_avoid r] with t ht
  by_cases h : t ∈ Ioo (0:ℝ) r
  · rw [back_of_mem _ _ h]
    exact packet_square hL a b hT hZ r x h
  have ho : t ∉ cut r := fun H => h ⟨H.1,lt_of_le_of_ne H.2 ht⟩
  simp only [packet_off hL a b hZ r x ho,back_off _ _ h,mul_zero]
  exact zero_bound

theorem packet_summable (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z) (r x : U) :
    Summable (packet hL a b hZ r x).hi.out := by
  let g := pair L a b 0 x x
  have H := back_spent (g := g) hT r.property.1
    (abs_nonneg (∫ z, g z ∂dt (T*((r:ℝ)-0))))
    (fun hp => ⟨pair_int hL a b hp le_rfl x x,le_abs_self _⟩)
  exact (((packet hL a b hZ r x).hi.clean hT.le).bound hT.le (H.1.const_mul _)
    (packet_major hL a b hT hZ r x)).1

theorem walsh_zero (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z) (x : U) :
    walsh hL a b hZ (0,x) = 0 := by
  let F := packet hL a b hZ 0 x
  have hh : ∀ k, F.hi.out k = 0 := by
    intro k
    have he := (F.hi.clean hT.le).norm k
    have ho : ∀ t, F.hi.data k t = 0 := fun t =>
      packet_off hL a b hZ 0 x (by simp [cut]) k
    simpa [ho] using he
  change F.total = 0
  rw [← norm_eq_zero,chaos_fst hT.le (F.total_mem hT.le),F.fst hT.le
    (packet_summable hL a b hT hZ _ _)]
  simp [hh]

theorem walsh_diff (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z)
    (hY : Predict Y) (r s x y : U) {f : ℝ → ℝ} (hf : Spent T f A)
    (hb : ∀ᵐ t, SquareBound (fun k => (packet hL a b hZ r x).hi.data k t -
      (packet hL a b hY s y).hi.data k t) (f t)) :
    ‖walsh hL a b hZ (r,x) - walsh hL a b hY (s,y)‖^2 ≤ boost^2 * A := by
  let F := packet hL a b hZ r x
  let G := packet hL a b hY s y
  change ‖F.total - G.total‖^2 ≤ _
  rw [F.sub_norm G hT.le (packet_summable hL a b hT hZ _ _) (packet_summable hL a b hT hY _ _)]
  exact mul_le_mul_of_nonneg_left (((F.hi.sub G.hi hT.le).bound hT.le hf.1 hb).2.trans hf.2)
    (sq_nonneg _)

def stepMajor (L a b T : ℝ) (r s x y : U) (t : ℝ) :=
  back T 0 r (energy L a b (T*((s:ℝ)-r)) x y) t + back T r s (pair L a b 0 y y) t

theorem packet_step_major (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z)
    (hrs : r ≤ s) (x y : U) :
    ∀ᵐ t, SquareBound (fun k => (packet hL a b hZ r x).hi.data k t -
      (packet hL a b hZ s y).hi.data k t)
      (((Real.sqrt L)⁻¹*‖Z‖)^2 * stepMajor L a b T r s x y t) := by
  filter_upwards [ae_avoid r,ae_avoid s] with t htr hts
  unfold stepMajor
  by_cases h : t ∈ Ioo (0:ℝ) r
  · rw [back_of_mem _ _ h,back_off _ _ (show t ∉ Ioo (r:ℝ) s from
      fun H => (not_lt.mpr h.2.le) H.1),add_zero]
    exact packet_step hL a b hT hZ hrs x y h
  have ho : t ∉ cut r := fun H => h ⟨H.1,lt_of_le_of_ne H.2 htr⟩
  simp only [packet_off hL a b hZ r x ho,back_off _ _ h,zero_add,zero_sub]
  by_cases h' : t ∈ Ioo (r:ℝ) s
  · rw [back_of_mem _ _ h']
    exact (packet_square hL a b hT hZ s y ⟨r.property.1.trans_lt h'.1,h'.2⟩).neg
  have ho' : t ∉ cut s := by
    intro H
    exact h' ⟨lt_of_not_ge (fun hh => ho ⟨H.1,hh⟩),lt_of_le_of_ne H.2 hts⟩
  simp only [packet_off hL a b hZ s y ho',neg_zero,back_off _ _ h',mul_zero]
  exact zero_bound

end KPZJT.Robin
