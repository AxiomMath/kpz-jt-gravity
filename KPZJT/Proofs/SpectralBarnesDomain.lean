module

public import KPZJT.Proofs.SpectralBarnes
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Sequences

public section

open Set Filter
open scoped Topology

namespace KPZJT

private theorem isClosed_natComplex : IsClosed (range fun n : ℕ => (n : ℂ)) := by
  refine isClosed_range_of_not_tendsto fun z φ hφ h => ?_
  have ht : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hlim : Tendsto (fun n => (φ n : ℝ)) atTop (𝓝 z.re) := by
    simpa only [Function.comp_def, Complex.natCast_re] using (Complex.continuous_re.tendsto z).comp h
  exact not_tendsto_atTop_of_tendsto_nhds hlim ht

theorem isOpen_barnesDomain (d : ℕ) : IsOpen (barnesDomain d) := by
  have hNeg : IsClosed nonpositiveIntegers := by
    have h := isClosed_natComplex.preimage continuous_neg
    convert h using 1
    ext z
    change (∃ n : ℕ, -(n : ℂ) = z) ↔ ∃ n : ℕ, (n : ℂ) = -z
    exact ⟨fun ⟨n,hn⟩ => ⟨n,by rw [← hn,neg_neg]⟩,
      fun ⟨n,hn⟩ => ⟨n,by rw [hn,neg_neg]⟩⟩
  have hPos : IsClosed nonnegativeIntegers := isClosed_natComplex
  let A := fun q : BarnesParams (d+1) => 2*q.1+q.2.2 0
  let B := fun (i : Fin (d+1)) (q : BarnesParams (d+1)) => 2*q.2.1-q.2.2 i
  let C := fun (i : Fin d) (q : BarnesParams (d+1)) => barnesDelta q i
  let D := fun q : BarnesParams (d+1) => q.1+q.2.1
  have hEq : barnesDomain d =
      A ⁻¹' nonpositiveIntegersᶜ ∩ (⋂ i, B i ⁻¹' nonpositiveIntegersᶜ) ∩
      (⋂ i, C i ⁻¹' nonnegativeIntegersᶜ) ∩ D ⁻¹' nonpositiveIntegersᶜ := by
    ext q
    simp [barnesDomain,A,B,C,D,and_assoc]
  rw [hEq]
  exact (((hNeg.isOpen_compl.preimage (by unfold A; fun_prop)).inter
    (isOpen_iInter_of_finite fun i => hNeg.isOpen_compl.preimage (by unfold B; fun_prop))).inter
    (isOpen_iInter_of_finite fun i => hPos.isOpen_compl.preimage (by unfold C barnesDelta; fun_prop))).inter
    (hNeg.isOpen_compl.preimage (by unfold D; fun_prop))

private theorem countable_affine_preimage {a b : ℂ} {S : Set ℂ} (hS : S.Countable) (ha : a ∉ S) :
    ((fun t => a+t*b) ⁻¹' S).Countable := by
  by_cases hb : b = 0
  · have hs : (fun t => a+t*b) ⁻¹' S = ∅ := by simp [hb,ha, Set.preimage_const_of_notMem]
    simp [hs]
  · exact hS.preimage fun u v h => mul_right_cancel₀ hb (add_left_cancel h)

@[expose] def barnesParameterLine {d : ℕ} (p q : BarnesParams d) (t : ℂ) : BarnesParams d :=
  (p.1+t*(q.1-p.1), p.2.1+t*(q.2.1-p.2.1),fun i => p.2.2 i+t*(q.2.2 i-p.2.2 i))

theorem barnesParameterLine_exceptional_countable {d : ℕ}
    {p q : BarnesParams (d+1)} (hp : p ∈ barnesDomain d) :
    ((barnesParameterLine p q ⁻¹' barnesDomain d)ᶜ).Countable := by
  let A := (fun t => 2*(barnesParameterLine p q t).1+(barnesParameterLine p q t).2.2 0) ⁻¹'
    nonpositiveIntegers
  let B := fun i : Fin (d+1) => (fun t => 2*(barnesParameterLine p q t).2.1-(barnesParameterLine p q t).2.2 i)
    ⁻¹' nonpositiveIntegers
  let C := fun i : Fin d => (fun t => barnesDelta (barnesParameterLine p q t) i) ⁻¹' nonnegativeIntegers
  let D := (fun t => (barnesParameterLine p q t).1+(barnesParameterLine p q t).2.1) ⁻¹' nonpositiveIntegers
  have hP : nonpositiveIntegers.Countable := countable_range _
  have hN : nonnegativeIntegers.Countable := countable_range _
  have hA : A.Countable := by
    convert countable_affine_preimage (b := 2*(q.1-p.1)+(q.2.2 0-p.2.2 0)) hP hp.1 using 2
    ext t
    simp only [barnesParameterLine]
    ring_nf
  have hB (i : Fin (d+1)) : (B i).Countable := by
    convert countable_affine_preimage (b := 2*(q.2.1-p.2.1)-(q.2.2 i-p.2.2 i)) hP (hp.2.1 i) using 2
    ext t
    simp only [barnesParameterLine]
    ring_nf
  have hC (i : Fin d) : (C i).Countable := by
    convert countable_affine_preimage (b := barnesDelta q i-barnesDelta p i) hN (hp.2.2.1 i) using 2
    ext t
    simp only [barnesParameterLine,barnesDelta]
    ring_nf
  have hD : D.Countable := by
    convert countable_affine_preimage (b := (q.1-p.1)+(q.2.1-p.2.1)) hP hp.2.2.2 using 2
    ext t
    simp only [barnesParameterLine]
    ring_nf
  refine (((hA.union (countable_iUnion hB)).union (countable_iUnion hC)).union hD).mono ?_
  intro t ht
  by_contra H
  apply ht
  refine ⟨fun h => H (Or.inl (Or.inl (Or.inl h))), fun i h => ?_, fun i h => ?_, fun h => H (Or.inr h)⟩
  · exact H (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,h⟩))))
  · exact H (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,h⟩)))

/-- Removing the nonresonance hyperplanes leaves a path-connected parameter domain. -/
theorem isPathConnected_barnesDomain (d : ℕ) : IsPathConnected (barnesDomain d) := by
  let p : BarnesParams (d+1) := (1,(d : ℂ)+1,fun i => i.val)
  have hChamber : verticalChamber p := by
    refine ⟨?_,?_,fun i => ?_⟩
    · norm_num [p,Complex.mul_re,Complex.add_re]
    · simp only [p,Complex.sub_re,Complex.mul_re,Complex.add_re,Complex.natCast_re,
        Complex.one_re,Complex.one_im,Complex.add_im, Fin.val_last]
      norm_num
      linarith [Nat.cast_nonneg (α := ℝ) d]
    · simp only [barnesDelta,p,Complex.sub_re,Complex.natCast_re,Fin.val_castSucc,Fin.val_succ]
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  have hp := verticalChamber_mem_barnesDomain hChamber
  refine ⟨p,hp,fun q hq => ?_⟩
  let P := barnesParameterLine p q
  let U := P ⁻¹' barnesDomain d
  have hU : IsPathConnected U := by
    have h := (barnesParameterLine_exceptional_countable (q := q) hp).isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
    simpa only [compl_compl] using h
  have hP0 : P 0 = p := by simp [P,barnesParameterLine]
  have hP1 : P 1 = q := by simp [P,barnesParameterLine]
  have h0 : (0 : ℂ) ∈ U := by
    change P 0 ∈ barnesDomain d
    rwa [hP0]
  have h1 : (1 : ℂ) ∈ U := by
    change P 1 ∈ barnesDomain d
    rwa [hP1]
  have hF : Continuous P := by unfold P barnesParameterLine; fun_prop
  have hPath := (hU.joinedIn 0 h0 1 h1).map hF.continuousOn
  rw [hP0,hP1] at hPath
  exact hPath.mono (image_preimage_subset _ _)

end KPZJT
