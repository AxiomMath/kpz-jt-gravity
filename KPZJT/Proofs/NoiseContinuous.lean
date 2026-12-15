import KPZJT.Proofs.NoiseNetSum
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Net

variable {T A : ℝ} {X : Box → H T}

theorem kolmogorov :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (X : Box → H T), Continuous X → X (0,0) = 0 →
      ∀ A, 0 ≤ A → Increment X A →
      ∃ Y : Ω → C(Box,ℝ), Measurable Y ∧ (∀ p, (fun ω => Y ω p) =ᵐ[noiseLaw T] X p) ∧
        Integrable (fun ω => ‖Y ω‖^32) (noiseLaw T) ∧
        (∫ ω, ‖Y ω‖^32 ∂noiseLaw T) ≤ C*A := by
  have hm : 0 < ∑' n, mesh n := mesh_sum.tsum_pos (fun n => (mesh_pos n).le) 0 (mesh_pos 0)
  have hf : 0 < factor := by unfold factor; positivity
  refine ⟨2^32 * factor * (∑' n, mesh n),by positivity,fun {T} X hc h0 A hA h => ?_⟩
  let u (n : ℕ) (ω : Ω) := moves (read X ω) n
  have hu (n : ℕ) : 0 ≤ ∫ ω, u n ω ∂noiseLaw T := integral_nonneg fun _ => moves_nn _ _
  have hs : Summable (fun n => ∫ ω, u n ω ∂noiseLaw T) :=
    (mesh_sum.mul_left (factor*A)).of_nonneg_of_le hu (fun n => (moves_bound hA h n).2)
  obtain ⟨ha,hi,he⟩ := series (f := u) (fun n ω => moves_nn _ _) (fun n => (moves_bound hA h n).1) hs
  obtain ⟨Y,hY,hp,hb⟩ := version_exists X hc h0 ha
  have hle : ∀ᵐ ω ∂noiseLaw T, ‖Y ω‖^32 ≤ 2^32 * ∑' n, u n ω := by
    filter_upwards [hb] with ω hw
    simpa only [mul_pow,budget_pow] using pow_le_pow_left₀ (norm_nonneg _) hw 32
  have hi' := hi.const_mul (2^32)
  have hiY : Integrable (fun ω => ‖Y ω‖^32) (noiseLaw T) := hi'.mono'
    ((hY.norm.pow_const _).aestronglyMeasurable) (by
      filter_upwards [hle] with ω hw
      rw [Real.norm_of_nonneg (by positivity)]
      exact hw)
  refine ⟨Y,hY,hp,hiY,(integral_mono_ae hiY hi' hle).trans ?_⟩
  rw [integral_const_mul,he]
  have ht := hs.tsum_le_tsum (fun n => (moves_bound hA h n).2) (mesh_sum.mul_left (factor*A))
  rw [tsum_mul_left] at ht
  convert mul_le_mul_of_nonneg_left ht (show 0 ≤ (2:ℝ)^32 by positivity) using 1
  ring

end Net

variable {L T C : ℝ}

theorem chaos_moment (hT : 0 ≤ T) {V Z : D T} (h : V-Z ∈ chaos T 1) :
    Integrable (fun ω => ‖V.2 ω - Z.2 ω‖^32) (noiseLaw T) ∧
    (∫ ω, ‖V.2 ω - Z.2 ω‖^32 ∂noiseLaw T) ≤ ‖V-Z‖^32 := by
  have hh : (V-Z).2 =ᵐ[noiseLaw T] fun ω => V.2 ω - Z.2 ω := Lp.coeFn_sub _ _
  have hm := (chaos_mem hT h).ae_eq hh
  have hn : lpNorm (fun ω => V.2 ω - Z.2 ω) 32 (noiseLaw T) ≤ ‖V-Z‖ := by
    rw [← toReal_eLpNorm,← eLpNorm_congr_ae hh,chaos_fst hT h]
    exact (ENNReal.le_ofReal_iff_toReal_le (chaos_mem hT h).ne (norm_nonneg _)).mp (chaos_norm hT h)
  have hm' : MemLp (fun ω => V.2 ω - Z.2 ω) (↑(32:ℕ)) (noiseLaw T) := by simpa using hm
  refine ⟨hm'.integrable_norm_pow (by decide),?_⟩
  rw [← lp_pow (by decide : 32 ≠ 0) hm'.aestronglyMeasurable,Nat.cast_ofNat]
  exact pow_le_pow_left₀ lpNorm_nonneg hn _

theorem interpolate {x d t A : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    (h : x^2 ≤ A * Real.sqrt d) (h' : x^2 ≤ 4*A * Real.sqrt t) :
    x^32 ≤ (A^12 * (4*A)^4 * t^2) * d^6 := by
  have h1 := pow_le_pow_left₀ (sq_nonneg x) h 12
  have h2 := pow_le_pow_left₀ (sq_nonneg x) h' 4
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [mul_pow A,mul_pow (4*A),show (12:ℕ)=2*6 from rfl,show (4:ℕ)=2*2 from rfl,
    pow_mul (Real.sqrt d),pow_mul (Real.sqrt t),Real.sq_sqrt hd,Real.sq_sqrt ht] at h3
  convert h3 using 1 <;> ring

theorem walsh_increment32 (hL : 0 < L) (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, 0 < T → T ≤ R → ∀ {Z : Field T} (hZ : Predict Z),
      Net.Increment (fun p => (walsh hL a b hZ p).2) (C*‖Z‖^32*T^2) := by
  obtain ⟨A,hA,h⟩ := walsh_bounds hL a b hR
  refine ⟨A^12*(4*A)^4,by positivity,fun T hT hTR Z hZ p q => ?_⟩
  let W := walsh hL a b hZ
  have hw (p : U × U) : W p ∈ chaos T 1 :=
    chaos_mono T (show p.1 ≤ 1 from p.1.property.2) (walsh_mem hL a b hT hZ p.1 p.2)
  have hm := chaos_moment hT.le ((chaos T 1).sub_mem (hw p) (hw q))
  have hs : ‖W p - W q‖^2 ≤ 4*(A*‖Z‖^2)*Real.sqrt T := by
    have h1 : ‖W p‖^2 ≤ A*‖Z‖^2*Real.sqrt T := (h _ hT hTR hZ p q).1
    have h2 : ‖W q‖^2 ≤ A*‖Z‖^2*Real.sqrt T := (h _ hT hTR hZ q p).1
    nlinarith [sq_nonneg (‖W p‖-‖W q‖),pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (W p) (W q)) 2]
  refine ⟨hm.1,hm.2.trans ?_⟩
  convert interpolate dist_nonneg hT.le (h _ hT hTR hZ p q).2 hs using 1
  ring

end KPZJT.Robin
