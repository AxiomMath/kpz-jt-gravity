module

public import KPZJT.Defs.SpectralContinuation
public import KPZJT.Defs.FiniteContour
public import KPZJT.Defs.FiniteScaling
import Mathlib.Tactic.LinearCombination

/-! Exact exponential coordinate change from Askey–Wilson to Barnes. -/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace KPZJT

/-- thm:main-dictionary, L875–879. The deformation parameter before choosing a mesh. -/
def dictionaryQ (eps : ℝ) : ℝ := Real.exp (-eps)

/-- thm:main-dictionary, L875–879. The positive and negative roots in their prescribed order. -/
def dictionaryRoots (eps u v r s : ℝ) : BoundaryRoots :=
  let q := dictionaryQ eps
  ⟨q ^ v, -(q ^ s), q ^ u, -(q ^ r)⟩

/-- thm:main-dictionary, L875–879. The same chart is used for the spectral coordinates and tilts. -/
def dictionaryExp (eps : ℝ) (w : ℂ) : ℂ := Complex.exp ((eps : ℂ) * w / 2)

/-- eq:intro-negative-exclusions, L885–888. Exclusions involving the negative roots. -/
def dictionaryNegativeRegular {d : ℕ} (u v r s : ℝ) (lam : Fin (d + 1) → ℝ) : Prop :=
  ((u : ℂ) + v + r + s) ∉ nonpositiveIntegers ∧
  (2 * (r : ℂ) + lam 0) ∉ nonpositiveIntegers ∧
  ∀ i, (2 * (s : ℂ) - lam i) ∉ nonpositiveIntegers

/-- thm:main-dictionary (i), L880–888. The regularity of both continuum values and the
additional exclusions at negative roots. -/
def dictionaryRegular {d : ℕ} (u v r s : ℝ) (lam : Fin (d + 1) → ℝ) : Prop :=
  ((u : ℂ), (v : ℂ), fun i => (lam i : ℂ)) ∈ barnesDomain d ∧
  ((u : ℂ), (v : ℂ), 0) ∈ barnesDomain 0 ∧ dictionaryNegativeRegular u v r s lam

/-- thm:main-dictionary (i), L880–888. The full finite-size restrictions. -/
def dictionaryFiniteRegular {d : ℕ} (eps u v r s : ℝ) (lam : Fin (d + 1) → ℝ) : Prop :=
  let q := dictionaryQ eps
  let R := dictionaryRoots eps u v r s
  physicalRoots q R ∧ awRegularRoots q R ∧ awRegularTilts q R (fun i => dictionaryExp eps (lam i))

/-- thm:main-dictionary (ii), L889–902. Translation by an imaginary period times an integer. -/
def imaginaryPeriodize (period : ℝ) (S : Set ℂ) : Set ℂ :=
  {z | ∃ a ∈ S, ∃ k : ℤ, z = a + (period : ℂ) * Complex.I * (k : ℂ)}

/-- thm:main-dictionary (ii), L897–899 and L4960–4965. The unperiodized transition
lattice from the two signs of the moving heads. -/
def transitionLattice {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin d) : Set ℂ :=
  Set.range (fun k : ℕ => barnesDelta p i - (k : ℂ)) ∪
  Set.range (fun k : ℕ => -barnesDelta p i + (k : ℂ))

/-- S-ct:open-kpz-future-collision-set, L8922–8936 and S-ct:lem1, L9314–9334.
Equal-sign moving heads or a terminal boundary resonance can pinch at every point.
Otherwise only the last transition adds the two propagated boundary strings. -/
def BarnesPinchData : Prop :=
  ∀ {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin d),
    let terminal := i.succ = Fin.last d
    let allPinch := barnesDelta p i ∈ nonnegativeIntegers ∨
      (terminal ∧ 2 * p.2.1 - p.2.2 (Fin.last d) ∈ nonpositiveIntegers)
    (allPinch → barnesCollision p i.castSucc = univ) ∧
    (¬allPinch →
      barnesCollision p i.castSucc = transitionLattice p i ∪
        (if i.succ = Fin.last d then
          barnesPropagatedLeft p i.castSucc ∪ barnesPropagatedRight p i.castSucc
         else ∅))

/-- thm:main-dictionary (ii), L889–897 and L4936–4946. Positive-root or transition pole strings. -/
def dictionaryStringCorrespondence (eps : ℝ) (a : ℂ) : Prop :=
  let q := dictionaryQ eps
  dictionaryExp eps ⁻¹' qPoleString q (dictionaryExp eps a) =
    imaginaryPeriodize (4 * Real.pi / eps) (leftBarnesString a) ∧
  dictionaryExp eps ⁻¹' qReciprocalString q (dictionaryExp eps a) =
    imaginaryPeriodize (4 * Real.pi / eps) (rightBarnesString (-a))

/-- thm:main-dictionary (ii), L900–902 and L4944–4945. Negative-root strings and
their reciprocals within the odd imaginary translates. -/
def dictionaryNegativeStringCorrespondence (eps a : ℝ) : Prop :=
  let q := dictionaryQ eps
  let shift := ((2 * Real.pi / eps : ℝ) : ℂ) * Complex.I
  dictionaryExp eps ⁻¹' qPoleString q (-dictionaryExp eps a) =
    imaginaryPeriodize (4 * Real.pi / eps) (leftBarnesString ((a : ℂ) + shift)) ∧
  dictionaryExp eps ⁻¹' qReciprocalString q (-dictionaryExp eps a) =
    imaginaryPeriodize (4 * Real.pi / eps) (rightBarnesString (-(a : ℂ) + shift))

/-- thm:main-dictionary (ii), L900–902. Odd imaginary translates for the negative roots. -/
def dictionaryNegativeLines (eps : ℝ) : Set ℂ :=
  {w | ∃ k : ℤ, w.im = (2 * Real.pi / eps) * (2 * (k : ℝ) + 1)}

/-- thm:main-dictionary (ii), L889–902 and L4970–4978. An upward simple lift of the
whole trace with connected sides containing the left and right half-planes. -/
def LiftedJordanSides (eps : ℝ) (trace inside outside : Set ℂ) : Prop :=
  let left := dictionaryExp eps ⁻¹' inside
  let right := dictionaryExp eps ⁻¹' outside
  (∃ lift : ℝ → ℂ, Continuous lift ∧ Function.Injective lift ∧
    Set.range lift = dictionaryExp eps ⁻¹' trace ∧
    ∀ s : ℝ, lift (s + 1) = lift s + (4 * (Real.pi : ℂ) / eps) * Complex.I) ∧
  left ∪ right = (dictionaryExp eps ⁻¹' trace)ᶜ ∧ Disjoint left right ∧
    IsConnected left ∧ IsConnected right ∧
    (∃ a : ℝ, {w : ℂ | w.re < a} ⊆ left) ∧ (∃ b : ℝ, {w : ℂ | b < w.re} ⊆ right)

/-- thm:main-dictionary (ii), L889–892 and L4970–4978. A continuous simple loop encloses
zero when zero lies off the trace in the bounded component of its complement. -/
def JordanSides (eps : ℝ) : Prop :=
  ∀ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) → γ 0 = γ 1 → InjOn γ (Ico 0 1) →
    let trace := γ '' Icc 0 1
    let inside := connectedComponentIn traceᶜ 0
    0 ∉ trace → Bornology.IsBounded inside →
    LiftedJordanSides eps trace inside (trace ∪ inside)ᶜ

/-- thm:main-dictionary (ii), L889–902 and L4970–4978. The winding-number specialization
on each admissible Askey–Wilson slice. -/
def dictionaryLiftedSides {d : ℕ} (eps : ℝ) (R : BoundaryRoots) (t : Fin (d + 1) → ℂ) : Prop :=
  ∀ C, AWAdmissible (dictionaryQ eps) R t C → ∀ i earlier, inUnitCube earlier →
    let gamma := awTrace C i earlier
    LiftedJordanSides eps gamma {z | z ∉ gamma ∧ awWinding C i earlier z = 1}
      {z | z ∉ gamma ∧ awWinding C i earlier z = 0}

/-- eq:intro-integrand-limit, L908–919. Explicit scalar normalization independent of w. -/
def dictionaryK (eps u v r s : ℝ) : ℂ :=
  ((1 - dictionaryQ eps) ^ (2 * (u + v)) * Real.Gamma (u + v + r + s) /
    ((4 : ℝ) ^ (u + v) * Real.Gamma (r + s)) : ℝ)

/-- eq:intro-integrand-limit, L903–919. The transformed finite-size differential form,
including each dz_i/dw_i. -/
def dictionaryIntegrand {d : ℕ} (eps u v r s : ℝ) (m : Fin (d + 1) → ℕ)
    (lam w : Fin (d + 1) → ℂ) : ℂ :=
  awIntegrand (dictionaryQ eps) (dictionaryRoots eps u v r s) m
    (fun i => dictionaryExp eps (lam i)) (fun i => dictionaryExp eps (w i)) *
  ∏ i, (eps : ℂ) / 2 * dictionaryExp eps (w i)

/-- eq:intro-integrand-limit, L908–919. The deterministic height centering and scalar
normalization in the transformed integrand. -/
def dictionaryCenteredIntegrand {d : ℕ} (eps u v r s : ℝ) (m : Fin (d + 1) → ℕ)
    (lam w : Fin (d + 1) → ℂ) : ℂ :=
  dictionaryIntegrand eps u v r s m lam w /
    (4 ^ (∑ i, m i) * Complex.exp ((eps : ℂ) / 2 * ∑ i, lam i * (m i : ℂ)) *
      dictionaryK eps u v r s)

/-- eq:intro-integrand-limit and Supplement S6, L903–919 and L10480–10506. The regularized
Barnes density with removable singularities filled through an analytic representative Xi. -/
def dictionaryContinuumDensity {d : ℕ} (p : BarnesParams (d + 1))
    (Xi : (Fin (d + 1) → ℂ) → ℂ) (w : Fin (d + 1) → ℂ) : ℂ :=
  (8 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ (d + 1) * reciprocalGamma (p.1 + p.2.1) *
    (∏ i : Fin d, reciprocalGamma (-barnesDelta p i)) * Xi w

/-- eq:intro-aw-J, L729–738 and L10385–10417. The denominators of the finite-size
integrand that depend on the spectral variables. -/
def dictionaryFiniteSafe {d : ℕ} (eps u v r s : ℝ) (lam w : Fin (d + 1) → ℂ) : Prop :=
  let q := dictionaryQ eps
  let R := dictionaryRoots eps u v r s
  let z := fun i => dictionaryExp eps (w i)
  let t := fun i => dictionaryExp eps (lam i)
  (∀ a ∈ ({(R.C : ℂ) / t 0, (R.D : ℂ) / t 0} : Set ℂ),
    a * z 0 ∉ qCollision q ∧ a / z 0 ∉ qCollision q) ∧
  (∀ a ∈ ({(R.A : ℂ) * t (Fin.last d), (R.B : ℂ) * t (Fin.last d)} : Set ℂ),
    a * z (Fin.last d) ∉ qCollision q ∧ a / z (Fin.last d) ∉ qCollision q) ∧
  ∀ (i : Fin d) (a b : Bool),
    t i.castSucc / t i.succ * dictionaryExp eps (barnesSign a * w i.castSucc + barnesSign b * w i.succ)
      ∉ qCollision q

/-- eq:intro-dictionary-limit, L920–931. The exact centered ratio at each integer size. -/
def dictionaryCenteredRatio {d : ℕ} (eps : ℝ) (m : Fin (d + 1) → ℕ)
    (lam : Fin (d + 1) → ℝ) (J Jden : ℂ) : ℂ :=
  Complex.exp (-(eps : ℂ) / 2 * ∑ i, (lam i : ℂ) * (m i : ℂ)) * J / Jden

/-- S-ct:def:open-kpz-pole-data, L8866–8875. The two strings meet precisely when
half of the difference of their heads is a nonnegative integer. -/
private theorem stringsMeet (a b : ℂ) :
    (leftBarnesString a ∩ rightBarnesString b).Nonempty ↔ (a - b) / 2 ∈ nonnegativeIntegers := by
  constructor
  · rintro ⟨w, ⟨j, rfl⟩, ⟨k, heq⟩⟩
    refine ⟨j+k, ?_⟩
    push_cast
    linear_combination heq / 2
  · rintro ⟨k, hk⟩
    refine ⟨b, ⟨k, ?_⟩, 0, by simp⟩
    linear_combination -2 * hk

/-- thm:main-dictionary (ii), L4960–4965 and S-ct:lem1, L9314–9331. The four
moving-head comparisons give the whole-plane exception or one of the two lattice signs. -/
private theorem movingPinch {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin d) (z : ℂ) :
    ((leftBarnesString (barnesDelta p i + z) ∪ leftBarnesString (barnesDelta p i - z)) ∩
      (rightBarnesString (-barnesDelta p i + z) ∪ rightBarnesString (-barnesDelta p i - z))).Nonempty ↔
    barnesDelta p i ∈ nonnegativeIntegers ∨ z ∈ transitionLattice p i := by
  let a := barnesDelta p i
  simp only [union_inter_distrib_right, inter_union_distrib_left, union_nonempty, stringsMeet]
  rw [show (a + z - (-a + z)) / 2 = a by ring, show (a - z - (-a - z)) / 2 = a by ring,
    show (a + z - (-a - z)) / 2 = a + z by ring, show (a - z - (-a + z)) / 2 = a - z by ring]
  have hp : a + z ∈ nonnegativeIntegers ↔ z ∈ range (fun k : ℕ => -a + (k : ℂ)) := by
    exact exists_congr fun k => by
      constructor <;> intro h <;> linear_combination h
  have hm : a - z ∈ nonnegativeIntegers ↔ z ∈ range (fun k : ℕ => a - (k : ℂ)) := by
    exact exists_congr fun k => by
      constructor <;> intro h <;> linear_combination -h
  rw [hp, hm, transitionLattice, mem_union]
  grind only

/-- S-ct:open-kpz-future-collision-set, L8922–8936 and S-ct:lem1, L9314–9334.
The last step adds a boundary pair and its four comparisons with moving heads. -/
private theorem barnesCollision_iff {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin d) (z : ℂ) :
    z ∈ barnesCollision p i.castSucc ↔
      (barnesDelta p i ∈ nonnegativeIntegers ∨
        (i.succ = Fin.last d ∧ 2 * p.2.1 - p.2.2 (Fin.last d) ∈ nonpositiveIntegers)) ∨
      z ∈ transitionLattice p i ∪
        (if i.succ = Fin.last d then
          barnesPropagatedLeft p i.castSucc ∪ barnesPropagatedRight p i.castSucc
         else ∅) := by
  simp only [barnesCollision, Fin.val_castSucc, i.isLt, dite_true, mem_ofPred_eq,
    barnesLeftPoles, barnesRightPoles, Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
  split
  · rename_i last
    change i.succ = Fin.last d at last
    let a := barnesDelta p i
    let b := 2 * p.2.1 - p.2.2 (Fin.last d)
    have boundary : (-b - b) / 2 ∈ nonnegativeIntegers ↔ b ∈ nonpositiveIntegers := by
      rw [show (-b - b) / 2 = -b by ring]
      exact exists_congr fun k => neg_eq_iff_eq_neg.symm
    have right : (a + z - b) / 2 ∈ nonnegativeIntegers ↔ z ∈ barnesPropagatedRight p i.castSucc := by
      apply exists_congr
      intro k
      dsimp [a, b, barnesDelta]
      rw [last]
      constructor
      · intro h
        linear_combination 2 * h
      · intro h
        linear_combination h / 2
    have left : (a - z - b) / 2 ∈ nonnegativeIntegers ↔ z ∈ barnesPropagatedLeft p i.castSucc := by
      apply exists_congr
      intro k
      dsimp [a, b, barnesDelta]
      rw [last]
      constructor
      · intro h
        linear_combination -2 * h
      · intro h
        linear_combination -h / 2
    rw [← neg_sub (2 * p.2.1), union_inter_distrib_right, inter_union_distrib_left,
      inter_union_distrib_left (leftBarnesString (-b)), union_nonempty, union_nonempty,
      movingPinch p i z]
    simp only [union_inter_distrib_right, inter_union_distrib_left, union_nonempty, stringsMeet,
      mem_union, last, true_and]
    rw [show -b - (-a + z) = a - z - b by ring,
        show -b - (-a - z) = a + z - b by ring, boundary, left, right]
    grind only
  · rename_i last
    change i.succ ≠ Fin.last d at last
    simp only [union_empty, last, false_and, or_false]
    exact movingPinch p i z

/-- S-ct:open-kpz-future-collision-set, L8922–8950 and S-ct:lem1, L9314–9334.
Exact classification for arbitrary complex boundary parameters and tilts. -/
theorem barnesPinchData : BarnesPinchData := by
  intro d p i terminal allPinch
  constructor
  · intro h
    exact eq_univ_of_forall fun z => (barnesCollision_iff p i z).2 (Or.inl h)
  · intro h
    ext z
    exact (barnesCollision_iff p i z).trans (or_iff_right h)

/-- S-ct:def2, L9241–9257 and S-ct:lem1, L9314–9334. On the Barnes domain both
whole-plane exceptions are excluded. -/
theorem barnesCollision_on_domain {d : ℕ} {p : BarnesParams (d + 1)}
    (hp : p ∈ barnesDomain d) (i : Fin d) :
    barnesCollision p i.castSucc = transitionLattice p i ∪
      (if i.succ = Fin.last d then
        barnesPropagatedLeft p i.castSucc ∪ barnesPropagatedRight p i.castSucc
       else ∅) := by
  apply (barnesPinchData p i).2
  exact fun h => h.elim (hp.2.2.1 i) fun ht => hp.2.1 (Fin.last d) ht.2

/-- S-ct:open-kpz-future-collision-set, L8922–8936. There is no future separator
at the last block, including in dimension one. -/
theorem barnesCollision_last {d : ℕ} (p : BarnesParams (d + 1)) :
    barnesCollision p (Fin.last d) = ∅ := by
  simp [barnesCollision]

end KPZJT
