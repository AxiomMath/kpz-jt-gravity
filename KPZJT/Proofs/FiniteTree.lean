import KPZJT.Proofs.FiniteAlgebra
import Mathlib.Dynamics.PeriodicPts.Defs

open scoped BigOperators

namespace KPZJT

private theorem iterate_card_eq_of_exists {V : Type*} [Fintype V] {parent : V → V} {r : V}
    (hr : parent r = r) {v : V} (h : ∃ n, parent^[n] v = r) :
    parent^[Fintype.card V] v = r := by
  classical
  let n := Nat.find h
  have hn : parent^[n] v = r := Nat.find_spec h
  let path (i : Fin n) := parent^[i.val] v
  have hne (i j : Fin n) (hij : i < j) : path i ≠ path j := by
    intro heq
    have hi : i.val < j.val := hij
    have hj := j.isLt
    have hp : parent^[n - j.val + i.val] v = parent^[n - j.val + j.val] v := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      exact congrArg (parent^[n - j.val]) heq
    rw [Nat.sub_add_cancel hj.le, hn] at hp
    exact Nat.not_lt_of_ge (Nat.find_min' h hp) (by omega)
  have hinj : Function.Injective path := by
    intro i j heq
    rcases lt_trichotomy i j with hlt | heq' | hgt
    · exact False.elim (hne i j hlt heq)
    · exact heq'
    · exact False.elim (hne j i hgt heq.symm)
  have hbound : n ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective path hinj
  rw [← Nat.sub_add_cancel hbound, Function.iterate_add_apply, hn, Function.iterate_fixed hr]

theorem exists_positive_rootedTree_of_rank {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (r : Configuration N) (rank : Configuration N → ℕ)
    (step : ∀ τ ≠ r, ∃ η, rank η < rank τ ∧
      0 < (asepGenerator (q : ℂ) (complexRates R) τ η).re) :
    ∃ parent : Configuration N → Configuration N, asRootedTree r parent ∧
      ∀ τ ≠ r, 0 < (asepGenerator (q : ℂ) (complexRates R) τ (parent τ)).re := by
  classical
  let parent : Configuration N → Configuration N :=
    fun τ => if h : τ = r then r else Classical.choose (step τ h)
  have hroot : parent r = r := by simp [parent]
  have hstep (τ : Configuration N) (h : τ ≠ r) : rank (parent τ) < rank τ ∧
      0 < (asepGenerator (q : ℂ) (complexRates R) τ (parent τ)).re := by
    simpa only [parent, dite_eq_right h] using Classical.choose_spec (step τ h)
  refine ⟨parent, ⟨hroot, fun τ => iterate_card_eq_of_exists hroot ?_⟩, fun τ h => (hstep τ h).2⟩
  refine (measure rank).wf.induction (C := fun η => ∃ n, parent^[n] η = r) τ (fun η ih => ?_)
  by_cases h : η = r
  · exact ⟨0, h⟩
  · obtain ⟨n, hn⟩ := ih (parent η) (hstep η h).1
    exact ⟨n + 1, by simpa only [Function.iterate_succ_apply] using hn⟩

private theorem asRootedTree_parent_ne {N : ℕ} {r : Configuration N}
    {parent : Configuration N → Configuration N} (ht : asRootedTree r parent)
    {τ : Configuration N} (hne : τ ≠ r) : parent τ ≠ τ := by
  intro h
  exact hne ((Function.iterate_fixed h _).symm.trans (ht.2 τ))

private theorem rootedTree_product_re {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (r : Configuration N) (parent : Configuration N → Configuration N) :
    (∏ τ ∈ Finset.univ.erase r, asepGenerator (q : ℂ) (complexRates R) τ (parent τ)).re =
      ∏ τ ∈ Finset.univ.erase r, (asepGenerator (q : ℂ) (complexRates R) τ (parent τ)).re := by
  classical
  let g (τ : Configuration N) := asepGenerator (q : ℂ) (complexRates R) τ (parent τ)
  have hprod : (∏ τ ∈ Finset.univ.erase r, g τ) =
      ((∏ τ ∈ Finset.univ.erase r, (g τ).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl (fun τ _ => (ofReal_asepGenerator_re q R τ (parent τ)).symm)
  exact (congrArg Complex.re hprod).trans (Complex.ofReal_re _)

open Classical in
private theorem rootedTree_term_re_nonneg {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (r : Configuration N) (parent : Configuration N → Configuration N) :
    0 ≤ (if asRootedTree r parent then
      (∏ τ ∈ Finset.univ.erase r, asepGenerator (q : ℂ) (complexRates R) τ (parent τ))
      else 0).re := by
  classical
  by_cases ht : asRootedTree r parent
  · rw [ite_eq_left ht, rootedTree_product_re]
    exact Finset.prod_nonneg fun τ hτ =>
      asepGenerator_re_nonneg_of_ne hR (asRootedTree_parent_ne ht (Finset.ne_of_mem_erase hτ))
  · rw [ite_eq_right ht, Complex.zero_re]

theorem treeWeight_re_nonneg {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (r : Configuration N) :
    0 ≤ (treeWeight (q : ℂ) (complexRates R) r).re := by
  classical
  unfold treeWeight
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun parent _ => rootedTree_term_re_nonneg hR r parent

theorem treeNormalizer_re_pos_of_rank {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (r : Configuration N) (rank : Configuration N → ℕ)
    (step : ∀ τ ≠ r, ∃ η, rank η < rank τ ∧
      0 < (asepGenerator (q : ℂ) (complexRates R) τ η).re) :
    0 < (treeNormalizer N (q : ℂ) (complexRates R)).re := by
  classical
  obtain ⟨parent, ht, hparent⟩ := exists_positive_rootedTree_of_rank q R r rank step
  have hp : 0 < (treeWeight (q : ℂ) (complexRates R) r).re := by
    unfold treeWeight
    rw [Complex.re_sum]
    refine Finset.sum_pos' (fun candidate _ => rootedTree_term_re_nonneg hR r candidate)
      ⟨parent, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left ht, rootedTree_product_re]
    exact Finset.prod_pos fun τ hτ => hparent τ (Finset.ne_of_mem_erase hτ)
  unfold treeNormalizer
  rw [Complex.re_sum]
  exact Finset.sum_pos' (fun η _ => treeWeight_re_nonneg hR η) ⟨r, Finset.mem_univ _, hp⟩

private def distanceToRight {N : ℕ} (τ : Configuration N) : ℕ :=
  ∑ i : Fin N, if τ i then N - i.val else 0

private theorem distanceToRight_update {N : ℕ} (τ : Configuration N) (i : Fin N) (b : Bool) :
    distanceToRight (Function.update τ i b) + (if τ i then N - i.val else 0) =
      distanceToRight τ + (if b then N - i.val else 0) := by
  let old (j : Fin N) := if τ j then N - j.val else 0
  let new (j : Fin N) := if Function.update τ i b j then N - j.val else 0
  have hsame : (∑ j ∈ Finset.univ.erase i, new j) = ∑ j ∈ Finset.univ.erase i, old j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [new, old, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hold := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin N))) old (Finset.mem_univ i)
  have hnew := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin N))) new (Finset.mem_univ i)
  change (∑ j : Fin N, new j) + old i =
    (∑ j : Fin N, old j) + (if b then N - i.val else 0)
  rw [← hnew, ← hold, hsame]
  simp only [new, Function.update_self]
  omega

private theorem asep_right_rank_step {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (τ : Configuration N) (hτ : τ ≠ fun _ => false) :
    ∃ η, distanceToRight η < distanceToRight τ ∧
      0 < (asepGenerator (q : ℂ) (complexRates R) τ η).re := by
  classical
  let occ := Finset.univ.filter (fun i : Fin N => τ i = true)
  have hocc : occ.Nonempty := by
    by_contra! hnone
    apply hτ
    funext i
    cases h : τ i
    · rfl
    · have hiOcc : i ∈ occ := by simp [occ, h]
      rw [hnone] at hiOcc
      exact False.elim (Finset.notMem_empty i hiOcc)
  let i := occ.max' hocc
  have hi : τ i = true := (Finset.mem_filter.mp (Finset.max'_mem occ hocc)).2
  have hiN := i.isLt
  by_cases hlast : i.val + 1 = N
  · refine ⟨Function.update τ i false, ?_, asepGenerator_re_pos_of_remove hR τ i hlast hi⟩
    have h := distanceToRight_update τ i false
    simp only [hi, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at h
    omega
  · let j : Fin N := ⟨i.val + 1, by omega⟩
    have hij : i < j := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
    have hj : τ j = false := by
      cases h : τ j
      · rfl
      · have hjOcc : j ∈ occ := by simp [occ, h]
        exact False.elim (hij.not_ge (Finset.le_max' occ j hjOcc))
    refine ⟨Function.update (Function.update τ i (τ j)) j (τ i), ?_,
      asepGenerator_re_pos_of_rightHop hR τ i j rfl hi hj⟩
    have h1 := distanceToRight_update τ i false
    have h2 := distanceToRight_update (Function.update τ i false) j true
    have hjN := j.isLt
    have hjval : j.val = i.val + 1 := rfl
    rw [hi, hj]
    simp only [hi, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at h1
    simp only [Function.update_of_ne hij.ne', hj, Bool.false_eq_true, ite_false,
      Nat.add_zero, ite_true] at h2
    omega

theorem treeNormalizer_re_pos {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) : 0 < (treeNormalizer N (q : ℂ) (complexRates R)).re :=
  treeNormalizer_re_pos_of_rank hR (fun _ => false) distanceToRight (asep_right_rank_step hR)

theorem treeNormalizer_ne_zero {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) : treeNormalizer N (q : ℂ) (complexRates R) ≠ 0 := by
  intro h
  have hpos := treeNormalizer_re_pos (N := N) hR
  simp [h] at hpos

theorem asepMass_nonneg {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ} (hR : physicalRates q R)
    (τ : Configuration N) : 0 ≤ asepMass q R τ := by
  have hmass : asepMass q R τ = (treeWeight (q : ℂ) (complexRates R) τ).re /
      (treeNormalizer N (q : ℂ) (complexRates R)).re := by
    apply Complex.ofReal_injective
    rw [ofReal_asepMass, Complex.ofReal_div, ofReal_treeWeight_re, ofReal_treeNormalizer_re]
  rw [hmass]
  exact div_nonneg (treeWeight_re_nonneg hR τ) (treeNormalizer_re_pos hR).le

theorem sum_asepMass_eq_one {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ} (hR : physicalRates q R) :
    (∑ τ : Configuration N, asepMass q R τ) = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_one, ofReal_asepMass, ← Finset.sum_div]
  exact div_self (treeNormalizer_ne_zero hR)

private def orbitReaches {V : Type*} (parent : V → V) (v r : V) : Prop :=
  ∃ n : ℕ, parent^[n] v = r

private theorem orbitReaches_trans {V : Type*} {f : V → V} {u v w : V}
    (huv : orbitReaches f u v) (hvw : orbitReaches f v w) : orbitReaches f u w := by
  obtain ⟨m, hm⟩ := huv
  obtain ⟨n, hn⟩ := hvw
  exact ⟨n + m, by rw [Function.iterate_add_apply, hm, hn]⟩

private theorem orbitReaches_of_agrees_off {V : Type*} {f g : V → V} {r : V}
    (h : ∀ v ≠ r, g v = f v) {v : V} (hv : orbitReaches f v r) : orbitReaches g v r := by
  obtain ⟨n, hn⟩ := hv
  induction n generalizing v with
  | zero => exact ⟨0, hn⟩
  | succ n ih =>
    by_cases hvr : v = r
    · exact ⟨0, hvr⟩
    · rw [Function.iterate_succ_apply, ← h v hvr] at hn
      obtain ⟨m, hm⟩ := ih hn
      exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩

private theorem orbitReaches_update_iff {V : Type*} [DecidableEq V]
    (f : V → V) (r z v : V) : orbitReaches (Function.update f r z) v r ↔ orbitReaches f v r := by
  constructor <;> apply orbitReaches_of_agrees_off <;> intro u hu <;>
    simp [Function.update_of_ne hu]

private def IsRootedParent {V : Type*} [Fintype V] (r : V) (f : V → V) : Prop :=
  f r = r ∧ ∀ v, f^[Fintype.card V] v = r

private theorem isRootedParent_update {V : Type*} [Fintype V] [DecidableEq V] (f : V → V)
    (r : V) (hf : ∀ v, orbitReaches f v r) :
    IsRootedParent r (Function.update f r r) := by
  refine ⟨Function.update_self r r f, fun v => iterate_card_eq_of_exists ?_ ?_⟩
  · exact Function.update_self r r f
  · exact (orbitReaches_update_iff f r r v).2 (hf v)

private noncomputable def cyclePredecessor {V : Type*} (f : V → V) (r : V) : V :=
  f^[Function.minimalPeriod f r - 1] r

private theorem cyclePredecessor_reaches {V : Type*} (f : V → V) (r : V) :
    orbitReaches f r (cyclePredecessor f r) := ⟨_, rfl⟩

private theorem cyclePredecessor_period_pos {V : Type*} {f : V → V} {r : V}
    (hf : ∀ v, orbitReaches f v r) : 0 < Function.minimalPeriod f r := by
  obtain ⟨n, hn⟩ := hf (f r)
  have hper : Function.IsPeriodicPt f (n + 1) r := by
    show f^[n + 1] r = r
    rwa [Function.iterate_succ_apply]
  exact hper.minimalPeriod_pos n.succ_pos

private theorem cyclePredecessor_apply {V : Type*} {f : V → V} {r : V}
    (hf : ∀ v, orbitReaches f v r) : f (cyclePredecessor f r) = r := by
  have hp := cyclePredecessor_period_pos hf
  calc
    _ = f^[Function.minimalPeriod f r - 1 + 1] r := (Function.iterate_succ_apply' _ _ _).symm
    _ = r := by rw [Nat.sub_add_cancel hp, Function.iterate_minimalPeriod]

private theorem cyclePredecessor_unique {V : Type*} {f : V → V} {r x : V}
    (hf : ∀ v, orbitReaches f v r) (hrx : orbitReaches f r x) (hx : f x = r) :
    cyclePredecessor f r = x := by
  obtain ⟨n, hn⟩ := hrx
  let p := Function.minimalPeriod f r
  have hp : 0 < p := cyclePredecessor_period_pos hf
  have hper : Function.IsPeriodicPt f (n % p + 1) r := by
    show f^[n % p + 1] r = r
    rw [Function.iterate_succ_apply', Function.iterate_mod_minimalPeriod_eq, hn, hx]
  have hle := Nat.le_of_dvd (Nat.succ_pos (n % p)) hper.minimalPeriod_dvd
  have hlt := Nat.mod_lt n hp
  have hnmod : n % p = p - 1 := by omega
  rw [cyclePredecessor, ← hnmod, Function.iterate_mod_minimalPeriod_eq, hn]

private abbrev OrbitMaps {V : Type*} (r : V) :=
  {f : V → V // ∀ v, orbitReaches f v r}

private abbrev OutgoingTrees {V : Type*} [Fintype V] (r : V) :=
  {p : V × (V → V) // IsRootedParent r p.2}

private abbrev IncomingTrees (V : Type*) [Fintype V] :=
  {p : V × (V → V) // IsRootedParent p.1 p.2}

private def outgoingOrbitEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) : OutgoingTrees r ≃ OrbitMaps r where
  toFun p := ⟨Function.update p.1.2 r p.1.1, fun v =>
    (orbitReaches_update_iff _ _ _ _).2 ⟨_, p.2.2 v⟩⟩
  invFun f := ⟨(f.1 r, Function.update f.1 r r), isRootedParent_update f.1 r f.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Function.update_self _ _ _
    · change Function.update (Function.update p.1.2 r p.1.1) r r = p.1.2
      rw [Function.update_idem, Function.update_eq_self_iff, p.2.1]
  right_inv f := by
    apply Subtype.ext
    change Function.update (Function.update f.1 r r) r (f.1 r) = f.1
    rw [Function.update_idem, Function.update_eq_self]

private theorem incomingOrbit_reaches {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    (p : IncomingTrees V) (v : V) : orbitReaches (Function.update p.1.2 p.1.1 r) v r := by
  have hx := (orbitReaches_update_iff p.1.2 p.1.1 r v).2 ⟨_, p.2.2 v⟩
  exact orbitReaches_trans hx ⟨1, Function.update_self _ _ _⟩

private noncomputable def incomingOrbitEquiv {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    IncomingTrees V ≃ OrbitMaps r where
  toFun p := ⟨Function.update p.1.2 p.1.1 r, incomingOrbit_reaches r p⟩
  invFun f := by
    let x := cyclePredecessor f.1 r
    have hx (v : V) : orbitReaches f.1 v x :=
      orbitReaches_trans (f.2 v) (cyclePredecessor_reaches f.1 r)
    exact ⟨(x, Function.update f.1 x x), isRootedParent_update f.1 x hx⟩
  left_inv p := by
    let f := Function.update p.1.2 p.1.1 r
    have hfxr : f p.1.1 = r := Function.update_self _ _ _
    have hrx : orbitReaches f r p.1.1 := (orbitReaches_update_iff _ _ _ _).2 ⟨_, p.2.2 r⟩
    have hx : cyclePredecessor f r = p.1.1 :=
      cyclePredecessor_unique (incomingOrbit_reaches r p) hrx hfxr
    apply Subtype.ext
    apply Prod.ext
    · exact hx
    · change Function.update f (cyclePredecessor f r) (cyclePredecessor f r) = p.1.2
      rw [hx]
      dsimp only [f]
      rw [Function.update_idem, Function.update_eq_self_iff, p.2.1]
  right_inv f := by
    let x := cyclePredecessor f.1 r
    have hx : f.1 x = r := cyclePredecessor_apply f.2
    apply Subtype.ext
    change Function.update (Function.update f.1 x x) x r = f.1
    rw [Function.update_idem, Function.update_eq_self_iff, hx]

open Classical in
private theorem sum_rootedMap_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (P : V × (V → V) → Prop) (F : V × (V → V) → ℂ) :
    (∑ p : {p // P p}, F p.1) = ∑ x : V, ∑ f : V → V, if P (x, f) then F (x, f) else 0 := by
  classical
  rw [← Fintype.sum_prod_type (fun p => if P p then F p else 0), ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) _).symm

open Classical in
private theorem sum_reindex_orbits {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (P : V × (V → V) → Prop) (F : V × (V → V) → ℂ) (G : U → ℂ)
    (e : {p // P p} ≃ U) (h : ∀ p, F p.1 = G (e p)) :
    (∑ v : V, ∑ f : V → V, if P (v, f) then F (v, f) else 0) = ∑ u : U, G u := by
  calc
    _ = ∑ p : {p // P p}, F p.1 := (sum_rootedMap_pairs P F).symm
    _ = _ := Fintype.sum_equiv e (fun p => F p.1) G h

private theorem orbitProduct_update {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → V → ℂ) (f : V → V) (r z : V) :
    (∏ v ∈ Finset.univ.erase r, g v (f v)) * g r z =
      ∏ v : V, g v (Function.update f r z v) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

open Classical in
private noncomputable def rootedParentWeight {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → V → ℂ) (r : V) : ℂ :=
  ∑ f : V → V, if IsRootedParent r f then ∏ v ∈ Finset.univ.erase r, g v (f v) else 0

open Classical in
private theorem rootedParentWeight_mul {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → V → ℂ) (r : V) (c : ℂ) :
    rootedParentWeight g r * c = ∑ f : V → V,
      if IsRootedParent r f then (∏ v ∈ Finset.univ.erase r, g v (f v)) * c else 0 := by
  unfold rootedParentWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : IsRootedParent r f <;> simp [h]

private theorem rootedParentWeight_balance {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → V → ℂ) (r : V) :
    (∑ v : V, rootedParentWeight g v * g v r) =
      rootedParentWeight g r * (∑ v : V, g r v) := by
  classical
  let weight (v : V) (f : V → V) :=
    ∏ x ∈ Finset.univ.erase v, g x (f x)
  let total (f : OrbitMaps r) := ∏ x : V, g x (f.1 x)
  have hin := sum_reindex_orbits (V := V) (U := OrbitMaps r)
    (fun p => IsRootedParent p.1 p.2) (fun p => weight p.1 p.2 * g p.1 r) total
    (incomingOrbitEquiv r)
    (fun p => orbitProduct_update g p.1.2 p.1.1 r)
  have hout := sum_reindex_orbits (V := V) (U := OrbitMaps r)
    (fun p => IsRootedParent r p.2) (fun p => weight r p.2 * g r p.1) total
    (outgoingOrbitEquiv r)
    (fun p => orbitProduct_update g p.1.2 r p.1.1)
  calc
    _ = ∑ v : V, ∑ f : V → V, if IsRootedParent v f then weight v f * g v r else 0 :=
      Finset.sum_congr rfl fun v _ => rootedParentWeight_mul g v (g v r)
    _ = ∑ f : OrbitMaps r, total f := hin
    _ = ∑ v : V, ∑ f : V → V, if IsRootedParent r f then weight r f * g r v else 0 := hout.symm
    _ = ∑ v : V, rootedParentWeight g r * g r v :=
      Finset.sum_congr rfl fun v _ => (rootedParentWeight_mul g r (g r v)).symm
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem treeWeight_balance {N : ℕ} (q : ℂ) (R : BoundaryRates ℂ) (r : Configuration N) :
    (∑ v : Configuration N, treeWeight q R v * asepGenerator q R v r) =
      treeWeight q R r * (∑ v : Configuration N, asepGenerator q R r v) := by
  exact rootedParentWeight_balance (asepGenerator q R) r

theorem asepMass_stationary {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ} (hR : physicalRates q R) :
    ASEPStationaryLaw (N := N) q R (asepMass q R) := by
  refine ⟨asepMass_nonneg hR, sum_asepMass_eq_one hR, fun r => ?_⟩
  simp only [ofReal_asepMass, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [treeWeight_balance, asepGenerator_row_sum, mul_zero, zero_div]

private theorem positive_support_closed {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (w : Configuration N → ℝ)
    (hw : ∀ η, (∑ τ, w τ * (asepGenerator (q : ℂ) (complexRates R) τ η).re) = 0)
    {a b : Configuration N} (ha : 0 < w a)
    (hab : 0 < (asepGenerator (q : ℂ) (complexRates R) a b).re) : 0 < w b := by
  classical
  let g (τ η : Configuration N) := (asepGenerator (q : ℂ) (complexRates R) τ η).re
  let pos := Finset.univ.filter fun τ : Configuration N => 0 < w τ
  let other := Finset.univ.filter fun τ : Configuration N => ¬ 0 < w τ
  have hrow (τ : Configuration N) : (∑ η ∈ pos, g τ η) + (∑ η ∈ other, g τ η) = 0 := by
    dsimp only [pos, other]
    rw [Finset.sum_filter_add_sum_filter_not]
    simpa only [g, Complex.re_sum, Complex.zero_re] using
      congrArg Complex.re (asepGenerator_row_sum (q : ℂ) (complexRates R) τ)
  have hother (τ : Configuration N) (hτ : 0 < w τ) (η : Configuration N) (hη : η ∈ other) :
      0 ≤ g τ η := by
    have hnη := (Finset.mem_filter.mp hη).2
    exact asepGenerator_re_nonneg_of_ne hR (fun h => hnη (h ▸ hτ))
  have hterm (τ : Configuration N) : w τ * (∑ η ∈ pos, g τ η) ≤ 0 := by
    by_cases hτ : 0 < w τ
    · have hrest := Finset.sum_nonneg (hother τ hτ)
      exact mul_nonpos_of_nonneg_of_nonpos hτ.le (by linarith [hrow τ])
    · have hpart : 0 ≤ ∑ η ∈ pos, g τ η := by
        apply Finset.sum_nonneg
        intro η hη
        have hpη := (Finset.mem_filter.mp hη).2
        exact asepGenerator_re_nonneg_of_ne hR (fun h => hτ (h ▸ hpη))
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hτ) hpart
  have hsum : (∑ τ, w τ * (∑ η ∈ pos, g τ η)) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun η _ => hw η
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun τ _ => hterm τ)).mp hsum a (Finset.mem_univ a)
  have hpos : (∑ η ∈ pos, g a η) = 0 := (mul_eq_zero.mp hz).resolve_left ha.ne'
  by_contra hbad
  have hb : b ∈ other := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbad⟩
  have hrest : 0 < ∑ η ∈ other, g a η := Finset.sum_pos' (hother a ha) ⟨b, hb, hab⟩
  linarith [hrow a]

private theorem positive_at_empty {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (w : Configuration N → ℝ)
    (hw : ∀ η, (∑ τ, w τ * (asepGenerator (q : ℂ) (complexRates R) τ η).re) = 0)
    (a : Configuration N) (ha : 0 < w a) : 0 < w (fun _ => false) := by
  refine (measure distanceToRight).wf.induction
    (C := fun τ => 0 < w τ → 0 < w (fun _ => false)) a (fun τ ih hτ => ?_) ha
  by_cases h : τ = fun _ => false
  · exact h ▸ hτ
  · obtain ⟨η, hη, hrate⟩ := asep_right_rank_step hR τ h
    exact ih η hη (positive_support_closed hR w hw hτ hrate)

private theorem sumZero_stationaryReal_zero {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (w : Configuration N → ℝ) (sum_w : (∑ τ, w τ) = 0)
    (hw : ∀ η, (∑ τ, w τ * (asepGenerator (q : ℂ) (complexRates R) τ η).re) = 0) : w = 0 := by
  classical
  by_contra hne
  have witness_pos : ∃ τ, 0 < w τ := by
    by_contra! hnonpos
    apply hne
    funext τ
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun τ _ => hnonpos τ)).mp sum_w τ (Finset.mem_univ τ)
  have witness_neg : ∃ τ, 0 < -w τ := by
    by_contra! hnonpos
    apply hne
    funext τ
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun τ _ => neg_nonpos.mp (hnonpos τ))).mp sum_w τ (Finset.mem_univ τ)
  obtain ⟨a, ha⟩ := witness_pos
  obtain ⟨b, hb⟩ := witness_neg
  have hwneg (η : Configuration N) :
      (∑ τ, (-w τ) * (asepGenerator (q : ℂ) (complexRates R) τ η).re) = 0 := by
    simp only [neg_mul, Finset.sum_neg_distrib, hw η, neg_zero]
  have ha0 := positive_at_empty hR w hw a ha
  have hb0 := positive_at_empty hR (fun τ => -w τ) hwneg b hb
  exact (neg_pos.mp hb0).not_gt ha0

theorem stationaryWeights_eq_mass_mul {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (f : Configuration N → ℂ)
    (hf : ∀ η, (∑ τ, f τ * asepGenerator (q : ℂ) (complexRates R) τ η) = 0)
    (τ : Configuration N) : f τ = (∑ η, f η) * (asepMass q R τ : ℂ) := by
  let c := ∑ τ, f τ
  let w (τ : Configuration N) := f τ - c * (asepMass q R τ : ℂ)
  have sum_w : (∑ τ, w τ) = 0 := by
    simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
      sum_asepMass_eq_one hR, Complex.ofReal_one, mul_one, c, sub_self]
  have hw (η : Configuration N) :
      (∑ τ, w τ * asepGenerator (q : ℂ) (complexRates R) τ η) = 0 := by
    simp only [w, sub_mul, Finset.sum_sub_distrib, mul_assoc c, ← Finset.mul_sum,
      hf η, (asepMass_stationary hR).2.2 η, mul_zero, sub_self]
  have him (τ η : Configuration N) : (asepGenerator (q : ℂ) (complexRates R) τ η).im = 0 := by
    simpa only [Complex.ofReal_im] using (congrArg Complex.im (ofReal_asepGenerator_re q R τ η)).symm
  have hr0 : (fun τ => (w τ).re) = 0 :=
    sumZero_stationaryReal_zero hR _ (by
      simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re sum_w) (fun η => by
      simpa only [Complex.re_sum, Complex.mul_re, him, mul_zero, sub_zero, Complex.zero_re] using
        congrArg Complex.re (hw η))
  have hi0 : (fun τ => (w τ).im) = 0 :=
    sumZero_stationaryReal_zero hR _ (by
      simpa only [Complex.im_sum, Complex.zero_im] using congrArg Complex.im sum_w) (fun η => by
      simpa only [Complex.im_sum, Complex.mul_im, him, mul_zero, zero_add, Complex.zero_im] using
        congrArg Complex.im (hw η))
  apply sub_eq_zero.mp
  exact Complex.ext (congrFun hr0 τ) (congrFun hi0 τ)

theorem asepMass_unique {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ} (hR : physicalRates q R)
    (μ : Configuration N → ℝ) (hμ : ASEPStationaryLaw q R μ) : μ = asepMass q R := by
  funext τ
  have h := stationaryWeights_eq_mass_mul hR (fun τ => (μ τ : ℂ)) hμ.2.2 τ
  simp only [← Complex.ofReal_sum, hμ.2.1, Complex.ofReal_one, one_mul] at h
  exact Complex.ofReal_injective h

end KPZJT
