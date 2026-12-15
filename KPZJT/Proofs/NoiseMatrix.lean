import KPZJT.Proofs.NoiseMinimum
import KPZJT.Proofs.NoiseAngular
import KPZJT.Proofs.NoiseTurn
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open Complex (I)
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {L T a b t : ℝ}

def blend (M : ι → ι → Motion) (z : ι → ℂ) (t : ℝ) : State :=
  ∑ i, ∑ j, (z i * conj (z j)) • M i j t

def qpath (M : ι → ι → Motion) (z : ι → ℂ) (t : ℝ) : Profile :=
  ⟨fun x => (blend M z t x).re,Complex.continuous_re.comp (blend M z t).continuous⟩

theorem qpath_apply (M : ι → ι → Motion) (z : ι → ℂ) (t : ℝ) (x : U) :
    qpath M z t x = quad (fun i j => M i j t x) z := by
  simp only [qpath,ContinuousMap.coe_mk,blend,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,quad]

theorem qpath_evolve (hL : 0 < L) (a b s : ℝ) (M : ι → ι → Motion) (z : ι → ℂ)
    (t : ℝ) (x : U) :
    evolve hL a b s (qpath M z t) x =
      quad (fun i j => evolve hL a b s (M i j t) x) z := by
  rw [← evolve_map hL a b s Complex.reCLM (blend M z t) _ (fun _ => rfl)]
  simp only [blend,map_sum,evolve_smul,Complex.reCLM_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,quad,Complex.re_sum]

theorem quad_sub (A B : ι → ι → ℂ) (r : ℝ) (z : ι → ℂ) :
    r⁻¹ * (quad A z - quad B z) =
      quad (fun i j => (r:ℂ)⁻¹ * (A i j - B i j)) z := by
  have he (i j : ι) : z i * conj (z j) * ((r:ℂ)⁻¹ * (A i j - B i j)) =
      (↑(r⁻¹):ℂ) * (z i * conj (z j) * A i j - z i * conj (z j) * B i j) := by
    rw [Complex.ofReal_inv]
    ring
  simp only [quad,he,← Finset.mul_sum,Finset.sum_sub_distrib,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]

theorem qpath_limit (hL : 0 < L) (M : ι → ι → Motion) (z : ι → ℂ)
    {V : ι → U → ℝ} (hc : ∀ i j, LeftTurn hL a b (M i j) t (fun x => V i x - V j x))
    (x : U) :
    Tendsto (fun δ : ℝ => δ⁻¹ * (qpath M z t x - evolve hL a b δ (qpath M z (t-δ)) x))
      (𝓝[>] 0) (𝓝 (angular (fun i j => M i j t x) (fun i => V i x) z)) := by
  have hh (i j) := (Turn.eval (hc i j) x).const_mul (z i * conj (z j))
  have he := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => hh i j))
  simp_rw [qpath_apply,qpath_evolve,quad_sub]
  exact (Complex.continuous_re.tendsto _).comp he

theorem matrix_positive (hL : 0 < L) (a b : ℝ) (hT : 0 ≤ T) (M : ι → ι → Motion)
    (hM : ∀ i j, Continuous (M i j))
    (h0 : ∀ z x, 0 ≤ quad (fun i j => M i j 0 x) z)
    (hd : ∀ t ∈ Ioc 0 T, ∃ V : ι → U → ℝ, ∀ i j,
      LeftTurn hL a b (M i j) t (fun x => V i x - V j x))
    (z : ι → ℂ) (ht : t ∈ Icc 0 T) (x : U) :
    0 ≤ quad (fun i j => M i j t x) z := by
  rw [← qpath_apply]
  have hg : Continuous (fun p : (ι → ℂ) × ℝ × U => qpath M p.1 p.2.1 p.2.2) := by
    simp only [qpath_apply,quad]
    apply Complex.continuous_re.comp
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_apply i).comp continuous_fst).mul (continuous_star.comp ((continuous_apply j).comp continuous_fst))).mul
      (((hM i j).comp continuous_snd.fst).eval continuous_snd.snd)
  apply heat_minimum hL a b hT (isCompact_closedBall 0 ‖z‖) hg
    (fun w _ y => by rw [qpath_apply];exact h0 w y) _ z (by simp) ht x
  intro s hs y w hw hmin
  obtain ⟨V,hV⟩ := hd s hs
  have hh := qpath_limit hL M w hV y
  have hm : IsMinOn (quad (fun i j => M i j s y)) (Metric.closedBall 0 ‖z‖) w := by
    simpa only [qpath_apply] using hmin
  rw [angular_zero _ _ _ hw hm] at hh
  exact hh

end KPZJT.Robin
