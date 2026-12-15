import KPZJT.Proofs.NoiseBoost
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

abbrev RV := Ω → ℝ

inductive Poly (S : Finset Coord) : U → RV → RV → Prop
  | const (r : U) (c : ℝ) : Poly S r (fun _ => c) (fun _ => c)
  | add {r X Y X' Y'} : Poly S r X Y → Poly S r X' Y' → Poly S r (X+X') (Y+Y')
  | smul {r X Y} (c : ℝ) : Poly S r X Y → Poly S r (c • X) (c • Y)
  | step {r s t k X Y} (hs : (k,s) ∈ S) (ht : (k,t) ∈ S) (hst : s < t)
      (htr : t ≤ r) : Poly S s X Y →
      Poly S r (boost • (X * inc k s t)) (Y * inc k s t)

namespace Poly

variable {S R : Finset Coord} {k : ℕ} {s t r u : U} {X Y : RV}

theorem mono (h : Poly S r X Y) (hru : r ≤ u)
    (hS : ∀ p ∈ S, p.2 ≤ r → p ∈ R) : Poly R u X Y := by
  induction h generalizing u with
  | const => exact const _ _
  | add _ _ ih ih' => exact add (ih hru hS) (ih' hru hS)
  | smul c _ ih => exact smul c (ih hru hS)
  | step hs ht hst htr _ ih =>
    have hsr := hst.le.trans htr
    exact step (hS _ hs hsr) (hS _ ht htr) hst (htr.trans hru)
      (ih le_rfl fun p hp h => hS p hp (h.trans hsr))

theorem meas (h : Poly S r X Y) {m : MeasurableSpace Ω}
    (hm : ∀ p ∈ S, p.2 ≤ r → Measurable[m] (W p)) :
    Measurable[m] X ∧ Measurable[m] Y := by
  induction h with
  | const => exact ⟨measurable_const,measurable_const⟩
  | add _ _ ih ih' => exact ⟨(ih hm).1.add (ih' hm).1,(ih hm).2.add (ih' hm).2⟩
  | smul c _ ih => exact ⟨(ih hm).1.const_smul c,(ih hm).2.const_smul c⟩
  | step hs ht hst htr _ ih =>
    have hsr := hst.le.trans htr
    have hi := (hm _ ht htr).sub (hm _ hs hsr)
    obtain ⟨hx,hy⟩ := ih (fun p hp h => hm p hp (h.trans hsr))
    exact ⟨(hx.mul hi).const_smul _,hy.mul hi⟩

theorem info_pair (h : Poly S r X Y) :
    Measurable[info (S:Set Coord)] X ∧ Measurable[info (S:Set Coord)] Y :=
  h.meas fun _ hp _ => info_meas hp

theorem past_pair (h : Poly S r X Y) : Measurable[noisePast r] X ∧ Measurable[noisePast r] Y :=
  h.meas fun p _ hp => past_W p.1 hp

theorem meas_pair (h : Poly S r X Y) : Measurable X ∧ Measurable Y :=
  h.meas fun _ _ _ => W_meas _

def Split (R : Finset Coord) (k : ℕ) (u t r : U) (X Y : RV) :=
  ∃ X₀ Y₀ X₁ Y₁, Poly R r X₀ Y₀ ∧ Poly R r X₁ Y₁ ∧
    X = X₀ + boost • (X₁ * inc k u t) ∧ Y = Y₀ + Y₁ * inc k u t

theorem split_trivial (h : Poly R r X Y) : Split R k u t r X Y :=
  ⟨X,Y,0,0,h,const _ 0,by simp,by simp⟩

theorem split_last (h : Poly S r X Y) (hmax : ∀ p ∈ S, p.2 ≤ t)
    (hprev : ∀ s, (k,s) ∈ S → s < t → s ≤ u)
    (hmem : 0 < u → (k,u) ∈ S.erase (k,t)) :
    Split (S.erase (k,t)) k u t r X Y := by
  classical
  induction h with
  | const => exact split_trivial (const _ _)
  | add _ _ ih ih' =>
    obtain ⟨X,Y,V,Z,hx,hv,rfl,rfl⟩ := ih
    obtain ⟨X',Y',V',Z',hx',hv',rfl,rfl⟩ := ih'
    exact ⟨X+X',Y+Y',V+V',Z+Z',hx.add hx',hv.add hv',
      by simp only [add_mul,smul_add]; abel,by simp only [add_mul]; abel⟩
  | smul c _ ih =>
    obtain ⟨X,Y,V,Z,hx,hv,rfl,rfl⟩ := ih
    refine ⟨c • X,c • Y,c • V,c • Z,hx.smul _,hv.smul _,?_,?_⟩ <;>
      ext ω <;> simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply] <;> ring
  | @step d a b j V Z ha hb hab hbd hv _ =>
    have hat : a < t := hab.trans_le (hmax _ hb)
    have hsub (p : Coord) (hp : p ∈ S) (hpa : p.2 ≤ a) : p ∈ S.erase (k,t) := by
      apply Finset.mem_erase.mpr
      exact ⟨fun h => (hpa.trans_lt hat).ne (congrArg Prod.snd h),hp⟩
    have hv' := hv.mono le_rfl hsub
    have ha' := hsub _ ha le_rfl
    by_cases he : (j,b) = (k,t)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have had : a ≤ d := hab.le.trans hbd
      have hv'' := hv.mono had hsub
      rcases (hprev a ha hab).eq_or_lt with rfl|hau
      · exact ⟨0,0,V,Z,const _ 0,hv'',by simp,by simp⟩
      have hu := hmem ((show (0:U) ≤ a from a.property.1).trans_lt hau)
      have hu' := (Finset.mem_erase.mp hu).2
      refine ⟨_,_,V,Z,step ha' hu hau ((hmax _ hu').trans hbd) hv',hv'',?_,?_⟩ <;>
        ext ω <;> simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,inc] <;> ring
    exact split_trivial (step ha' (Finset.mem_erase.mpr ⟨he,hb⟩) hab hbd hv')

end Poly
end KPZJT.Robin
