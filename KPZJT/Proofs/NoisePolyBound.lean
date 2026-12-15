import KPZJT.Proofs.NoisePoly
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Poly
variable {S : Finset Coord} {r : U} {X Y : RV}

theorem eq_const (h : Poly S r X Y) (hS : S = ∅) :
    ∃ c : ℝ, X = (fun _ => c) ∧ Y = (fun _ => c) := by
  induction h with
  | const _ c => exact ⟨c,rfl,rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨c,rfl,rfl⟩ := ih
    obtain ⟨d,rfl,rfl⟩ := ih'
    exact ⟨c+d,rfl,rfl⟩
  | smul c _ ih =>
    obtain ⟨d,rfl,rfl⟩ := ih
    exact ⟨c*d,rfl,rfl⟩
  | step hs => simp [hS] at hs

theorem pred_exists {t : U} (k : ℕ) (hmax : ∀ p ∈ S, p.2 ≤ t) :
    ∃ u : U, u ≤ t ∧ (∀ p ∈ S.erase (k,t), k = p.1 → p.2 ≤ u) ∧
      (0 < u → (k,u) ∈ S.erase (k,t)) := by
  classical
  let R := (S.erase (k,t)).filter fun p => k = p.1
  by_cases hR : R.Nonempty
  · obtain ⟨⟨l,u⟩,hu,h⟩ := R.exists_max_image Prod.snd hR
    obtain ⟨he,hk⟩ := Finset.mem_filter.mp hu
    change k = l at hk
    subst l
    exact ⟨u,hmax _ (Finset.mem_erase.mp he).2,
      fun p hp hkp => h p (Finset.mem_filter.mpr ⟨hp,hkp⟩),fun _ => he⟩
  exact ⟨0,t.property.1,fun p hp h => (hR ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩⟩).elim,
    fun h => (lt_irrefl _ h).elim⟩

theorem bound {T : ℝ} (hT : 0 ≤ T) (h : Poly S r X Y) : Bound (noiseLaw T) X Y := by
  classical
  induction S using Finset.strongInductionOn generalizing X Y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · obtain ⟨c,rfl,rfl⟩ := h.eq_const hS
      exact Bound.const _ c
    obtain ⟨⟨k,t⟩,ht,hmax⟩ := S.exists_max_image Prod.snd hS
    obtain ⟨u,hu,hprev,hmem⟩ := pred_exists k hmax
    have hp (s : U) (h : (k,s) ∈ S) (hst : s < t) : s ≤ u :=
      hprev (k,s) (Finset.mem_erase.mpr ⟨fun e => hst.ne (Prod.mk.inj e).2,h⟩) rfl
    obtain ⟨X₀,Y₀,X₁,Y₁,h₀,h₁,rfl,rfl⟩ := h.split_last hmax hp hmem
    have hsub := Finset.erase_ssubset ht
    refine Bound.step (ih _ hsub h₀) (ih _ hsub h₁) (inc_law hT k hu) ?_ ?_
    · exact indep_inc T (h₀.info_pair.1.prodMk h₁.info_pair.1) hu hprev
    exact indep_inc T (h₀.info_pair.2.prodMk h₁.info_pair.2) hu hprev

end Poly
end KPZJT.Robin
