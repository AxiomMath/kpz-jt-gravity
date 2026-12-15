import KPZJT.Proofs.FiniteAWStage

open Set MeasureTheory
open scoped Topology

namespace KPZJT

private def AWStage.safe {d : ℕ} (S : AWStage) (q : ℝ) (R : BoundaryRoots)
    (t : Fin (d+1) → ℂ) (i : Fin (d+1)) : Prop :=
  ∀ z ∈ S.trace, z ≠ 0 ∧
    z ∉ qPoleString q ((R.A : ℂ)*t i) ∧ z ∉ qPoleString q ((R.B : ℂ)*t i) ∧
    z ∉ qReciprocalString q ((R.A : ℂ)*t i) ∧ z ∉ qReciprocalString q ((R.B : ℂ)*t i) ∧
    z ∉ awAvoidance q t i

private theorem awStage_safe_of_loops {d : ℕ} (S : AWStage) (q : ℝ) (R : BoundaryRoots)
    (t : Fin (d+1) → ℂ) (i : Fin (d+1))
    (h : ∀ j, ∃ a : Fin 4 → ℂ, a 0 = (R.A : ℂ)*t i ∧ a 1 = (R.B : ℂ)*t i ∧
      (S.loops j).separates (insert 0 (awInteriorStrings q a)) (awExteriorStrings q a)
        (awAvoidance q t i)) :
    S.safe q R t i := by
  intro z hz
  obtain ⟨_,⟨j,rfl⟩,hz'⟩ := mem_iUnion₂.mp hz
  obtain ⟨a,ha,hb,hs⟩ := h j
  have hd := (Set.disjoint_left.mp hs.1) hz'
  rw [← ha, ← hb]
  exact ⟨fun he => hd (Or.inl (Or.inl (Or.inl he))),
    fun h => hd (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨0,h⟩)))),
    fun h => hd (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨1,h⟩)))),
    fun h => hd (Or.inl (Or.inr (mem_iUnion.mpr ⟨0,h⟩))),
    fun h => hd (Or.inl (Or.inr (mem_iUnion.mpr ⟨1,h⟩))),
    fun h => hd (Or.inr h)⟩

noncomputable def awInitialQuartet {d : ℕ} (R : BoundaryRoots)
    (t : Fin (d+1) → ℂ) : Fin 4 → ℂ :=
  ![R.A*t 0,R.B*t 0,R.C/t 0,R.D/t 0]

private theorem continuousOn_awNextQuartet {d : ℕ} (R : BoundaryRoots)
    (t : Fin (d+1) → ℂ) (i : Fin d) :
    ContinuousOn (awNextQuartet R t i) ({0}ᶜ : Set ℂ) := by
  rw [continuousOn_pi]
  intro j
  fin_cases j
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const.mul continuousOn_id
  · exact continuousOn_const.div continuousOn_id (fun x hx => hx)

theorem exists_awStages_prefix {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} (hR : physicalRoots q R) (hroots : awRegularRoots q R)
    (ht : awRegularTilts q R t) (n : ℕ) (hn : n ≤ d) :
    ∃ S : ℕ → AWStage,
      (S 0).good q (awInitialQuartet R t) (awAvoidance q t 0) 0 ∧
      (∀ i (hi : i ≤ n), (S i).safe q R t ⟨i,by omega⟩) ∧
      (∀ i (hi : i < n) (z : ℂ), z ∈ (S i).trace →
        (S (i+1)).good q (awNextQuartet R t ⟨i,by omega⟩ z)
          (awAvoidance q t ⟨i+1,by omega⟩) z) := by
  induction n with
  | zero =>
    let a := awInitialQuartet R t
    obtain ⟨L,hL⟩ := exists_aw_quartet_loop hR.1 hR.2.1 ht.1 0 a
      (awFirstQuartet_regular hR hroots ht)
    obtain ⟨δ,hδ,hd⟩ := L.separation_distance hR.1 hR.2.1 ht.1 0 a hL
    let S : AWStage := ⟨fun _ => L,
      (finite_singleton L).subset (fun _ ⟨_,he⟩ => he.symm), fun _ => 0, measurable_const,δ,hδ⟩
    refine ⟨fun _ => S, ⟨hL,hd⟩, ?_,?_⟩
    · intro i hi
      have he : i = 0 := by omega
      subst i
      exact awStage_safe_of_loops S q R t 0 (fun _ => ⟨a,rfl,rfl,hL⟩)
    · intro i hi
      omega
  | succ n ih =>
    obtain ⟨S,hS₀,hSsafe,hSstep⟩ := ih (by omega)
    let j : Fin d := ⟨n,by omega⟩
    let K := (S n).trace
    have hK₀ : K ⊆ ({0}ᶜ : Set ℂ) := fun z hz => (hSsafe n le_rfl z hz).1
    have hreg (z : ℂ) (hz : z ∈ K) (k l : Fin 4) :
        awNextQuartet R t j z k * awNextQuartet R t j z l ∉ qCollision q := by
      obtain ⟨hz₀,hIA,hIB,hEA,hEB,hV⟩ := hSsafe n le_rfl z hz
      exact awNextQuartet_regular hR ht j hz₀ hIA hIB hEA hEB hV k l
    obtain ⟨T,hT,hTL⟩ := exists_aw_stage hR.1 hR.2.1 ht.1 j.succ (S n).isCompact_trace
      (S n).nonempty_trace isOpen_compl_singleton hK₀ (awNextQuartet R t j)
      (continuousOn_awNextQuartet R t j) hreg
    have htsafe : T.safe q R t j.succ := awStage_safe_of_loops T q R t j.succ (fun k => by
      obtain ⟨z,_,h⟩ := hTL k
      exact ⟨awNextQuartet R t j z,rfl,rfl,h⟩)
    let U (m : ℕ) := if m = n+1 then T else S m
    refine ⟨U,?_,?_,?_⟩
    · dsimp only [U]
      rw [ite_eq_right (by omega : 0 ≠ n+1)]
      exact hS₀
    · intro i hi
      by_cases he : i = n+1
      · subst i
        simp only [U,ite_eq_left rfl]
        exact htsafe
      · simpa only [U,ite_eq_right he] using hSsafe i (by omega)
    · intro i hi z hz
      by_cases he : i = n
      · subst i
        have hne : n ≠ n+1 := by omega
        simp only [U,ite_eq_left rfl]
        exact hT z (by simpa only [U,ite_eq_right hne] using hz)
      · have hi₁ : i+1 ≠ n+1 := by omega
        have hi₀ : i ≠ n+1 := by omega
        simpa only [U,ite_eq_right hi₁] using hSstep i (by omega) z
          (by simpa only [U,ite_eq_right hi₀] using hz)

private def awStageHistory (S : ℕ → AWStage) (θ : ℕ → ℝ) : ℕ → ℂ
  | 0 => ((S 0).selected 0).param (θ 0)
  | n+1 => ((S (n+1)).selected (awStageHistory S θ n)).param (θ (n+1))

private theorem awStageHistory_eq_of_agree (S : ℕ → AWStage) (θ φ : ℕ → ℝ)
    (n : ℕ) (h : ∀ j ≤ n, θ j = φ j) : awStageHistory S θ n = awStageHistory S φ n := by
  induction n with
  | zero => rw [awStageHistory, awStageHistory, h 0 le_rfl]
  | succ n ih =>
    rw [awStageHistory, awStageHistory, h (n+1) le_rfl, ih (fun j hj => h j (by omega))]

private theorem awStageHistory_mem_trace (S : ℕ → AWStage) (θ : ℕ → ℝ)
    (n : ℕ) (h : θ n ∈ Icc (0 : ℝ) 1) : awStageHistory S θ n ∈ (S n).trace := by
  cases n
  · exact (S 0).mem_trace ((S 0).chooseLoop 0) ⟨θ 0,h,rfl⟩
  · exact (S (_+1)).mem_trace ((S (_+1)).chooseLoop (awStageHistory S θ _)) ⟨_,h,rfl⟩

private theorem measurable_awStageHistory (S : ℕ → AWStage) (n : ℕ) :
    Measurable (fun θ : ℕ → ℝ => awStageHistory S θ n) := by
  induction n with
  | zero => exact ((S 0).selected 0).smooth.continuous.measurable.comp (measurable_pi_apply 0)
  | succ n ih => exact (S (n+1)).measurable_eval.comp (ih.prodMk (measurable_pi_apply (n+1)))

private noncomputable def awExtendUnitParameters {n : ℕ} (p : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then p ⟨j,h⟩ else 0

private theorem measurable_awExtendUnitParameters (n : ℕ) :
    Measurable (awExtendUnitParameters (n := n)) := by
  apply Measurable.of_eval
  intro j
  dsimp only [awExtendUnitParameters]
  split_ifs with h
  · exact measurable_pi_apply (⟨j,h⟩ : Fin n)
  · exact measurable_const

private noncomputable def awStageBefore (S : ℕ → AWStage) {n : ℕ} (p : Fin n → ℝ) : ℂ :=
  if n = 0 then 0 else awStageHistory S (awExtendUnitParameters p) (n-1)

private theorem measurable_awStageBefore (S : ℕ → AWStage) (n : ℕ) :
    Measurable (awStageBefore S (n := n)) := by
  change Measurable (fun p : Fin n → ℝ => if n = 0 then 0 else
    awStageHistory S (awExtendUnitParameters p) (n-1))
  by_cases h : n = 0
  · simpa only [ite_eq_left h] using (measurable_const (a := (0 : ℂ)))
  · simpa only [ite_eq_right h, Function.comp_def] using
      (measurable_awStageHistory S (n-1)).comp (measurable_awExtendUnitParameters n)

private noncomputable def awStageLoops (S : ℕ → AWStage) {r : ℕ}
    (i : Fin r) (p : Fin i.val → ℝ) : AWSmoothLoop :=
  (S i.val).selected (awStageBefore S p)

private theorem awStageLoops_eq_history {r : ℕ} (S : ℕ → AWStage)
    (i : Fin r) (θ : ℕ → ℝ) :
    (awStageLoops S i (fun j => θ j.val)).param (θ i.val) = awStageHistory S θ i.val := by
  dsimp only [awStageLoops, awStageBefore]
  cases hi : i.val with
  | zero =>
    simp only [ite_true,awStageHistory]
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, awStageHistory]
    congr 2
    exact awStageHistory_eq_of_agree S _ _ n (fun j hj => by
      unfold awExtendUnitParameters
      rw [dite_eq_left (by omega : j < n+1)])

private theorem awQuartet_awStageLoops_zero {d : ℕ} (S : ℕ → AWStage) (R : BoundaryRoots)
    (t : Fin (d+1) → ℂ) (p : Fin (0 : Fin (d+1)).val → ℝ) :
    awQuartet R t (awFamilyOfLoops (awStageLoops S)) 0 p = awInitialQuartet R t := rfl

private theorem awQuartet_awStageLoops_succ {d : ℕ} (S : ℕ → AWStage) (R : BoundaryRoots)
    (t : Fin (d+1) → ℂ) (j : Fin d) (p : Fin j.succ.val → ℝ) :
    awQuartet R t (awFamilyOfLoops (awStageLoops S)) j.succ p =
      awNextQuartet R t j (awStageBefore S p) := by
  have hne : j.succ.val ≠ 0 := by simp
  have hj' : j.succ.val - 1 = j.val := by simp
  rw [awQuartet, dite_eq_right hne]
  dsimp only []
  let k : Fin (d+1) := ⟨j.succ.val - 1, by have := j.isLt; omega⟩
  have hk : k = j.castSucc := Fin.ext hj'
  let θ : ℕ → ℝ := awExtendUnitParameters p
  have hcut (m : Fin k.val) : θ m.val = p ⟨m.val, by have h := m.isLt; dsimp [k] at h; omega⟩ := by
    dsimp only [θ, awExtendUnitParameters]
    rw [dite_eq_left (by have h := m.isLt; dsimp [k] at h; omega)]
  have hkcut : θ k.val = p ⟨k.val, by dsimp [k]; omega⟩ := by
    dsimp only [θ, awExtendUnitParameters]
    rw [dite_eq_left (by dsimp [k]; omega)]
  have heval : ((awStageLoops S k (fun m => p ⟨m.val,by
      have h := m.isLt; dsimp [k] at h; omega⟩)).param (p ⟨k.val,by dsimp [k]; omega⟩)) =
      awStageBefore S p := by
    simp only [awStageBefore, ite_eq_right hne]
    simpa only [hcut, hkcut] using awStageLoops_eq_history S k θ
  change ![(R.A : ℂ)*t j.succ,(R.B : ℂ)*t j.succ,
    t k * ((awStageLoops S k _).param _) / t j.succ,
    t k / (t j.succ * ((awStageLoops S k _).param _))] = _
  rw [heval]
  simp only [hk,awNextQuartet,div_mul_eq_mul_div,div_div]

theorem exists_aw_admissible {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} (hR : physicalRoots q R) (hroots : awRegularRoots q R)
    (ht : awRegularTilts q R t) : ∃ C, AWAdmissible q R t C := by
  classical
  obtain ⟨S,hS₀,hSsafe,hSstep⟩ := exists_awStages_prefix hR hroots ht d le_rfl
  let L := awStageLoops S (r := d+1)
  let C := awFamilyOfLoops L
  have hGood (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) :
      (S i.val).good q (awQuartet R t C i p) (awAvoidance q t i) (awStageBefore S p) := by
    refine Fin.cases ?_ (fun j => ?_) i p hp
    · intro p hp
      rw [awQuartet_awStageLoops_zero]
      exact hS₀
    · intro p hp
      rw [awQuartet_awStageLoops_succ]
      have hIn : awStageBefore S p ∈ (S j.val).trace := by
        simp only [awStageBefore, Fin.val_succ, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        exact awStageHistory_mem_trace S (awExtendUnitParameters p) j.val (by
          simpa only [awExtendUnitParameters, Fin.val_succ, dite_eq_left (Nat.lt_succ_self j.val)] using
            hp ⟨j.val,Nat.lt_succ_self j.val⟩)
      exact hSstep j.val j.isLt _ hIn
  let K := ⋃ i : Fin (d+1), (S i.val).trace
  have hK : IsCompact K := isCompact_iUnion (fun i : Fin (d+1) => (S i.val).isCompact_trace)
  have hK₀ : 0 ∉ K := fun h => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (hSsafe i.val (Nat.le_of_lt_succ i.isLt) 0 hi).1 rfl
  have htrace (i : Fin (d+1)) (p : Fin i.val → ℝ) : awTrace C i p ⊆ K := fun _ hz =>
    mem_iUnion.mpr ⟨i,(S i.val).mem_trace ((S i.val).chooseLoop (awStageBefore S p)) hz⟩
  let K' := ⋃ i : Fin (d+1), ⋃ T ∈ range (S i.val).loops, deriv T.param '' Icc 0 1
  have hK' : IsCompact K' := isCompact_iUnion fun i : Fin (d+1) =>
    (S i.val).finite_loops.isCompact_biUnion fun T _ =>
      isCompact_Icc.image (T.smooth.continuous_deriv le_rfl)
  obtain ⟨B,hB⟩ := hK'.isBounded.subset_closedBall (0 : ℂ)
  have hB' (i : Fin (d+1)) (p : Fin i.val → ℝ) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ‖deriv (L i p).param θ‖ ≤ B := by
    have hm : deriv (L i p).param θ ∈ K' := mem_iUnion.mpr
      ⟨i,mem_iUnion₂.mpr ⟨L i p,mem_range_self _,mem_image_of_mem _ hθ⟩⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using hB hm
  let p₀ : Fin (0 : Fin (d+1)).val → ℝ := fun _ => 0
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB' 0 p₀ 0 (left_mem_Icc.mpr zero_le_one))
  let sep (i : Fin (d+1)) := (S i.val).separation
  let ds := Finset.univ.image sep
  have hds : ds.Nonempty := ⟨sep 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  let δ := ds.min' hds
  have hδ : 0 < δ := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem ds hds)
    simpa only [δ,← hi,sep] using (S i.val).separation_pos
  have hw (i : Fin (d+1)) (p : Fin i.val → ℝ) (z : ℂ) (hz : z ∉ (L i p).trace) :
      awWinding C i p z = TauCeti.Contour.windingNumber (L i p).param 0 1 z :=
    awWinding_eq_tauCeti_of_piecewise C i p (.of_contDiffOn (L i p).smooth.contDiffOn) hz
  refine ⟨C,?_,?_,⟨B,?_⟩,⟨K,hK,hK₀,fun i p _ => htrace i p⟩,?_,⟨δ,hδ,?_⟩⟩
  · intro i
    exact ((S i.val).measurable_eval.comp
      (((measurable_awStageBefore S i.val).comp measurable_fst).prodMk measurable_snd)).comp
        measurable_subtype_coe
  · intro i
    simp only [C, awDerivative_familyOfLoops]
    have hMeas : Measurable (fun v : (Fin i.val → ℝ) × ℝ => deriv (L i v.1).param v.2) :=
      (S i.val).measurable_deriv.comp
        (((measurable_awStageBefore S i.val).comp measurable_fst).prodMk measurable_snd)
    have hIf : Measurable (fun v : (Fin i.val → ℝ) × ℝ =>
        if v.2 ∈ Ioo (0 : ℝ) 1 then deriv (L i v.1).param v.2 else 0) := by
      let E : Set ((Fin i.val → ℝ) × ℝ) := Prod.snd ⁻¹' Ioo (0 : ℝ) 1
      have hs : MeasurableSet E := measurable_snd measurableSet_Ioo
      have hm := @Measurable.piecewise _ _ E _ _ _ _ (Classical.decPred _) hs hMeas
        (measurable_const (a := (0 : ℂ)))
      convert hm using 1
      ext v
      by_cases hv : v.2 ∈ Ioo (0 : ℝ) 1 <;> simp [E,Set.piecewise,hv]
    exact hIf.comp measurable_subtype_coe
  · intro i p hp
    calc
      _ ≤ ∫ _ in Icc (0 : ℝ) 1, B := by
        apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
        refine ae_of_all _ (fun θ => ?_)
        change ‖awDerivative C i p θ‖ ≤ B
        rw [show awDerivative C i p θ =
          if θ ∈ Ioo (0 : ℝ) 1 then deriv (L i p).param θ else 0 from awDerivative_familyOfLoops _ _ _ _]
        split_ifs with h
        · exact hB' i p θ (Ioo_subset_Icc_self h)
        · simpa using hB₀
      _ = B := by simp
  · intro i p hp
    obtain ⟨⟨hD,hI,hE⟩,_⟩ := hGood i p hp
    have hOff (z : ℂ) (hz : z ∈ insert 0 (awInteriorStrings q (awQuartet R t C i p)) ∪
        awExteriorStrings q (awQuartet R t C i p) ∪ awAvoidance q t i) : z ∉ (L i p).trace :=
      fun hz' => Set.disjoint_left.mp hD hz' hz
    refine ⟨(L i p).smooth.continuous.continuousOn,(L i p).closed,(L i p).simple,
      fun _ => (L i p).smooth.contDiffOn,
      fun z hz => (hw i p z hz).symm ▸ (L i p).positive z hz, ?_,?_,?_⟩
    · have h₀ : 0 ∈ insert 0 (awInteriorStrings q (awQuartet R t C i p)) := mem_insert _ _
      exact (hw i p 0 (hOff 0 (Or.inl (Or.inl h₀)))).trans (hI 0 h₀)
    · intro z hz
      exact (hw i p z (hOff z (Or.inl (Or.inl (Or.inr hz))))).trans (hI z (Or.inr hz))
    · intro z hz
      exact (hw i p z (hOff z (Or.inl (Or.inr hz)))).trans (hE z hz)
  · intro i p hp z hz w h
    have hδi : δ ≤ (S i.val).separation :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    apply hδi.trans ((hGood i p hp).2 z hz w ?_)
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

end KPZJT
