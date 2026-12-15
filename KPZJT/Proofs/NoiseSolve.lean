import KPZJT.Proofs.NoiseField
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T R k : ℝ}

theorem update_existsUnique (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) :
    ∃! Z : Paths T, update hL a b hT f Z = Z := by
  let : Nonempty (Paths T) := ⟨empty T⟩
  let : CompleteSpace (Paths T) := @IsClosed.completeSpace_coe _ _ _ _ (pred_closed T)
  obtain ⟨k,hk,h⟩ := picard_contract hL a b hT
  have hc := h T hT le_rfl f
  let U := hc.fixedPoint _
  refine ⟨up k U,?_,?_⟩
  · have H : down k (update hL a b hT f (up k U)) = U := hc.fixedPoint_isFixedPt
    exact (up_down k _).symm.trans (congrArg (up k) H)
  intro Y hy
  have H : picard hL a b hT k f (down k Y) = down k Y := by rw [picard,up_down,hy]
  exact (up_down k Y).symm.trans (congrArg (up k) (hc.fixedPoint_unique H))

def solve (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) : Paths T :=
  (update_existsUnique hL a b hT f).exists.choose

theorem solve_eq (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) :
    update hL a b hT f (solve hL a b hT f) = solve hL a b hT f :=
  (update_existsUnique hL a b hT f).exists.choose_spec

theorem solve_point (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (p : U × U) :
    (solve hL a b hT f).val p = diag T (start L a b T f p) +
      walsh hL a b (solve hL a b hT f).property p :=
  congrArg (fun Z : Paths T => Z.val p) (solve_eq hL a b hT f).symm

theorem solve_zero (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (x : U) :
    (solve hL a b hT f).val (0,x) = diag T (f x) := by
  rw [solve_point,walsh_zero hL a b hT,add_zero]
  simp [start,act]

theorem solve_empty (hL : 0 < L) (a b : ℝ) (hT : 0 < T) : solve hL a b hT 0 = empty T := by
  obtain ⟨C,hC,h⟩ := walsh_bounds hL a b hT
  refine (update_existsUnique hL a b hT 0).unique (solve_eq ..) ?_
  apply Subtype.ext
  ext1 p
  have H := (h T hT le_rfl (empty T).property p p).1
  have he : (empty T).val = 0 := rfl
  rw [show ‖(empty T).val‖ = 0 from norm_eq_zero.mpr he] at H
  have hw : walsh hL a b (empty T).property p = 0 := by
    rw [← norm_eq_zero,← sq_eq_zero_iff]
    exact le_antisymm (by simpa using H) (sq_nonneg _)
  change diag T (start L a b T 0 p) + walsh hL a b (empty T).property p = 0
  simp [hw,start,act,diag]

theorem picard_diff (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T (hT : 0 < T), T ≤ R → ∀ k (f g : Profile) (Z : Paths T),
      dist (picard hL a b hT k f Z) (picard hL a b hT k g Z) ≤ C * ‖f-g‖ := by
  obtain ⟨C,hC,h⟩ := act_bd (E := ℝ) hL a b hR
  have hc : 0 < C := by linarith
  refine ⟨C,hc,fun T hT hTR k f g Z => down_le (by positivity) ?_⟩
  intro s y
  change ‖(diag T (start L a b T f (s,y)) + _) - (diag T (start L a b T g (s,y)) + _)‖ ≤ _
  rw [add_sub_add_right_eq_sub,diag_sub,diag_norm,start,start,← act_sub (good_K hL a b).reg]
  exact (h _ ((mul_le_of_le_one_right hT.le s.property.2).trans hTR) _ _).trans
    (le_mul_of_one_le_right (by positivity) (grow_one _ (mul_nonneg hT.le s.property.1)))

theorem solve_lipschitz (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T (hT : 0 < T), T ≤ R → ∀ f g : Profile,
      dist (solve hL a b hT f) (solve hL a b hT g) ≤ C * ‖f-g‖ := by
  obtain ⟨C,hC,h⟩ := picard_diff hL a b hR
  obtain ⟨k,hk,hk'⟩ := picard_contract hL a b hR
  have hg := grow_pos k R
  refine ⟨2*C*grow k R,by positivity,fun T hT hTR f g => ?_⟩
  let : Nonempty (Paths T) := ⟨empty T⟩
  let : CompleteSpace (Paths T) := @IsClosed.completeSpace_coe _ _ _ _ (pred_closed T)
  have h1 (f : Profile) : down k (solve hL a b hT f) = (hk' _ hT hTR f).fixedPoint _ := by
    apply ContractingWith.fixedPoint_unique
    rw [Function.IsFixedPt,picard,up_down,solve_eq]
  have h2 := up_bound hT k (down k (solve hL a b hT f)) (down k (solve hL a b hT g))
  rw [up_down,up_down,h1 f,h1 g] at h2
  have h3 := (hk' _ hT hTR f).fixedPoint_lipschitz_in_map (hk' _ hT hTR g) (h _ hT hTR k f g)
  norm_num at h3
  refine h2.trans ?_
  convert mul_le_mul h3 (grow_mono k hTR) (grow_pos ..).le
    (dist_nonneg.trans h3) using 1
  ring

theorem solve_bd (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T (hT : 0 < T), T ≤ R → ∀ f : Profile,
      ‖(solve hL a b hT f).val‖ ≤ C * ‖f‖ := by
  obtain ⟨C,hC,h⟩ := solve_lipschitz hL a b hR
  refine ⟨C,hC,fun T hT hTR f => ?_⟩
  simpa only [solve_empty hL a b hT,Subtype.dist_eq,show (empty T).val = 0 from rfl,
    dist_zero_right,sub_zero] using h _ hT hTR f 0

end KPZJT.Robin
