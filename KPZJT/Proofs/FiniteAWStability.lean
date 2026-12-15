import KPZJT.Proofs.FiniteAWLocalFamily

open Set Metric
open scoped Topology

namespace KPZJT

private theorem isOpen_inverse_with_zero {U : Set ℂ} (hU : IsOpen U)
    {M : ℝ} (hM : 0 < M) (hfar : ∀ z, M < ‖z‖ → z ∈ U) :
    IsOpen (insert 0 ({0}ᶜ ∩ (fun z : ℂ => z⁻¹) ⁻¹' U)) := by
  let V : Set ℂ := {0}ᶜ ∩ (fun z : ℂ => z⁻¹) ⁻¹' U
  have hV : IsOpen V := continuousOn_inv₀.isOpen_inter_preimage isOpen_compl_singleton hU
  have hball : ball (0 : ℂ) M⁻¹ ⊆ insert 0 V := by
    intro z hz
    by_cases hzero : z = 0
    · exact Or.inl hzero
    right
    refine ⟨hzero,?_⟩
    apply hfar
    have hh : ‖z‖ < M⁻¹ := by simpa only [mem_ball,dist_zero_right] using hz
    rw [norm_inv, lt_inv_comm₀ hM (norm_pos_iff.mpr hzero)]
    exact hh
  have he : insert 0 V = ball (0 : ℂ) M⁻¹ ∪ V := by
    ext z
    exact ⟨fun h => (mem_insert_iff.mp h).elim (fun hz => Or.inl (hz ▸
      mem_ball_self (inv_pos.mpr hM))) Or.inr,
      fun h => h.elim (fun hz => hball hz) (fun hv => Or.inr hv)⟩
  rw [show insert 0 ({0}ᶜ ∩ (fun z : ℂ => z⁻¹) ⁻¹' U) = insert 0 V from rfl, he]
  exact isOpen_ball.union hV

private theorem qPoleStrings_scaled {q : ℝ} (a : ℂ) :
    qPoleString q a = (fun z : ℂ => a * z) '' qPoleString q 1 := by
  ext z
  simp only [qPoleString_mem_iff, mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact ⟨(q : ℂ)^n, ⟨n,hn,(one_mul _).symm⟩, rfl⟩
  · rintro ⟨w,⟨n,hn,rfl⟩,rfl⟩
    exact ⟨n,hn,by rw [one_mul]⟩

private theorem aw_quartet_multiply_subset_local {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (U : Set ℂ) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (hsubset : awInteriorStrings q a ⊆ U) :
    ∃ W : Set (Fin 4 → ℂ), IsOpen W ∧ a ∈ W ∧ ∀ b ∈ W, awInteriorStrings q b ⊆ U := by
  let K := insert 0 (qPoleString q 1)
  have hK : IsCompact K := isCompact_insert_zero_qPoleString hq hq₁ 1
  let f (j : Fin 4) (p : (Fin 4 → ℂ) × ℂ) := p.1 j * p.2
  have hf (j : Fin 4) : Continuous (f j) := ((continuous_apply j).comp continuous_fst).mul continuous_snd
  have hsub (j : Fin 4) : {a} ×ˢ K ⊆ (f j) ⁻¹' U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hxa : x = a := hx
    subst x
    rcases mem_insert_iff.mp hy with rfl | hy
    · simpa only [mem_preimage,f,mul_zero] using h₀
    · exact hsubset (mem_iUnion.mpr ⟨j, (qPoleStrings_scaled (a j)).symm ▸ mem_image_of_mem _ hy⟩)
  choose W V hW _ ha hVK hWV using
    fun j : Fin 4 => generalized_tube_lemma isCompact_singleton hK (hU.preimage (hf j)) (hsub j)
  refine ⟨⋂ j, W j,isOpen_iInter_of_finite hW,mem_iInter.mpr (fun j => ha j (mem_singleton a)),?_⟩
  · intro b hb z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    rw [qPoleStrings_scaled] at hj
    obtain ⟨w,hw,rfl⟩ := hj
    exact hWV j (show (b,w) ∈ W j ×ˢ V j from ⟨mem_iInter.mp hb j,hVK j (Or.inr hw)⟩)

theorem AWSmoothLoop.separates_open_quartets {d : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q < 1) {t : Fin (d+1) → ℂ} (ht : ∀ i, t i ≠ 0)
    (i : Fin (d+1)) {a : Fin 4 → ℂ} (L : AWSmoothLoop)
    (hL : L.separates (insert 0 (awInteriorStrings q a)) (awExteriorStrings q a) (awAvoidance q t i)) :
    ∃ W : Set (Fin 4 → ℂ), IsOpen W ∧ a ∈ W ∧ ∃ δ > 0, ∀ b ∈ W,
      L.separates (insert 0 (awInteriorStrings q b)) (awExteriorStrings q b) (awAvoidance q t i) ∧
      ∀ z ∈ L.trace, ∀ w ∈ (insert 0 (awInteriorStrings q b)) ∪
        awExteriorStrings q b ∪ awAvoidance q t i, δ ≤ dist z w := by
  obtain ⟨δ,hδ,hd⟩ := L.separation_distance hq hq₁ ht i a hL
  have htrace : L.trace.Nonempty := ⟨L.param 0,0,left_mem_Icc.mpr zero_le_one,rfl⟩
  let Uin := {z : ℂ | L.coordinate z < 1 ∧ δ/2 < infDist z L.trace}
  let Uout := {z : ℂ | 1 < L.coordinate z ∧ δ/2 < infDist z L.trace}
  have hUin : IsOpen Uin := (isOpen_lt L.continuous_coordinate continuous_const).inter
    (isOpen_lt continuous_const (continuous_infDist_pt L.trace))
  have hUout : IsOpen Uout :=
    (isOpen_lt (continuous_const (y := (1 : ℝ))) L.continuous_coordinate).inter
      (isOpen_lt (continuous_const (y := δ/2)) (continuous_infDist_pt L.trace))
  have hoff (z : ℂ) (hz : z ∈ insert 0 (awInteriorStrings q a) ∪
      awExteriorStrings q a ∪ awAvoidance q t i) : L.coordinate z ≠ 1 :=
    fun hy => Set.disjoint_left.mp hL.1 ((L.mem_trace_iff z).mpr hy) hz
  have hInf (z : ℂ) (hz : z ∈ insert 0 (awInteriorStrings q a) ∪
      awExteriorStrings q a ∪ awAvoidance q t i) : δ/2 < infDist z L.trace := by
    apply (half_lt_self hδ).trans_le
    exact (le_infDist htrace).mpr (fun y hy => by rw [dist_comm]; exact hd y hy z hz)
  have hUinI (z : ℂ) (hz : z ∈ insert 0 (awInteriorStrings q a)) : z ∈ Uin := by
    have hzU : z ∈ insert 0 (awInteriorStrings q a) ∪ awExteriorStrings q a ∪ awAvoidance q t i :=
      Or.inl (Or.inl hz)
    refine ⟨?_,hInf z hzU⟩
    by_contra! h
    have he := L.winding z (hoff z hzU)
    rw [ite_eq_right h.not_gt, hL.2.1 z hz] at he
    exact one_ne_zero he
  have hUoutE : awExteriorStrings q a ⊆ Uout := by
    intro z hz
    have hzU : z ∈ insert 0 (awInteriorStrings q a) ∪ awExteriorStrings q a ∪ awAvoidance q t i :=
      Or.inl (Or.inr hz)
    refine ⟨?_,hInf z hzU⟩
    by_contra! h
    have hlt := h.lt_of_ne (hoff z hzU)
    have he := L.winding z (hoff z hzU)
    rw [ite_eq_left hlt, hL.2.2 z hz] at he
    exact zero_ne_one he
  obtain ⟨M,hM,hfar⟩ := L.outside_of_large
  obtain ⟨B,hB⟩ := L.isCompact_trace.isBounded.subset_closedBall 0
  have hBU : ∀ z, max M (B+δ) < ‖z‖ → z ∈ Uout := by
    intro z hz
    refine ⟨hfar z ((le_max_left _ _).trans_lt hz), (half_lt_self hδ).trans_le ?_⟩
    apply (le_infDist htrace).mpr
    intro y hy
    have hyn : ‖y‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hB hy
    have hzn := (le_max_right M (B+δ)).trans_lt hz
    have he := norm_sub_norm_le z y
    rw [dist_eq_norm]
    linarith
  obtain ⟨U,hU,haU,hUI⟩ := aw_quartet_multiply_subset_local hq hq₁ a Uin hUin
    (hUinI 0 (mem_insert _ _)) (fun z hz => hUinI z (Or.inr hz))
  let inverseU := insert 0 ({0}ᶜ ∩ (fun z : ℂ => z⁻¹) ⁻¹' Uout)
  have hinverseU : IsOpen inverseU :=
    isOpen_inverse_with_zero hUout (hM.trans_le (le_max_left _ _)) hBU
  have hinvI : awInteriorStrings q a ⊆ inverseU := by
    intro z hz
    by_cases hzero : z = 0
    · exact Or.inl hzero
    right
    refine ⟨hzero,hUoutE ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨j,z,⟨hj,hzero⟩,rfl⟩
  obtain ⟨V,hV,haV,hVI⟩ :=
    aw_quartet_multiply_subset_local hq hq₁ a inverseU hinverseU (mem_insert _ _) hinvI
  refine ⟨U ∩ V,hU.inter hV,⟨haU,haV⟩,δ/2,half_pos hδ,?_⟩
  intro b hb
  have hI (w : ℂ) (hw : w ∈ insert 0 (awInteriorStrings q b)) : w ∈ Uin :=
    (mem_insert_iff.mp hw).elim (fun e => e ▸ hUinI 0 (mem_insert _ _)) (fun h => hUI b hb.1 h)
  have hE (w : ℂ) (hw : w ∈ awExteriorStrings q b) : w ∈ Uout := by
    obtain ⟨j,v,⟨hv,hv₀⟩,rfl⟩ := mem_iUnion.mp hw
    exact ((mem_insert_iff.mp (hVI b hb.2 (mem_iUnion.mpr ⟨j,hv⟩))).resolve_left hv₀).2
  have hD (z : ℂ) (hz : z ∈ L.trace) (w : ℂ)
      (hw : w ∈ insert 0 (awInteriorStrings q b) ∪ awExteriorStrings q b ∪ awAvoidance q t i) :
      δ/2 ≤ dist z w := by
    rw [dist_comm]
    refine le_trans ?_ (infDist_le_dist_of_mem hz)
    rcases hw with (hw | hw) | hw
    · exact (hI w hw).2.le
    · exact (hE w hw).2.le
    · exact (hInf w (Or.inr hw)).le
  refine ⟨⟨Set.disjoint_left.mpr ?_,?_,?_⟩,hD⟩
  · intro w hwL hw
    have he := hD w hwL w hw
    rw [dist_self] at he
    exact (half_pos hδ).not_ge he
  · intro w hw
    rw [L.winding w (hI w hw).1.ne, ite_eq_left (hI w hw).1]
  · intro w hw
    rw [L.winding w (hE w hw).1.ne', ite_eq_right (hE w hw).1.not_gt]

end KPZJT
