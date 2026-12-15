import KPZJT.Proofs.RobinOperator
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T t ε : ℝ} {A : Type*} [TopologicalSpace A]

def caloric (hL : 0 < L) (a b t : ℝ) : Profile := evolve hL a b t 1

theorem caloric_cont (hL : 0 < L) (a b : ℝ) : Continuous (caloric hL a b) :=
  evolve_cont hL a b continuous_id (continuous_const (y := (1:Profile)))

theorem caloric_step (hL : 0 < L) (a b : ℝ) (g : ℝ → Profile) (hε : 0 < ε)
    (ht : 0 < t) (x : U)
    (h : ∀ s ∈ Icc 0 t, ∀ y, g t x / caloric hL a b t x + ε*t ≤
      g s y / caloric hL a b s y + ε*s)
    (hd : Tendsto (fun δ : ℝ => δ⁻¹ * (g t x - evolve hL a b δ (g (t-δ)) x))
      (𝓝[>] 0) (𝓝 0)) : False := by
  let H := caloric hL a b
  have hp (s : ℝ) (y : U) : 0 < H s y := evolve_one hL a b s y
  have hd' : 0 ≤ -(ε * H t x) := by
    apply le_of_tendsto hd
    filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
    let c := g t x / H t x + ε*δ
    have hs : 0 ≤ t-δ := sub_nonneg.mpr hδ.2.le
    have hc (y : U) : (c • H (t-δ)) y ≤ g (t-δ) y := by
      change c * H (t-δ) y ≤ _
      apply (le_div_iff₀ (hp ..)).mp
      dsimp [c,H]
      linarith [h (t-δ) ⟨hs,sub_le_self _ hδ.1.le⟩ y]
    have hm := evolve_mono hL a b δ hc x
    have he : evolve hL a b δ (H (t-δ)) = H t := by
      unfold H caloric
      rw [← evolve_add hL a b hδ.1.le hs,add_sub_cancel]
    rw [map_smul,he,ContinuousMap.smul_apply,smul_eq_mul,show c = g t x/H t x + ε*δ from rfl,
      add_mul,div_mul_cancel₀ _ (hp ..).ne'] at hm
    rw [inv_mul_le_iff₀ hδ.1]
    linarith
  exact (neg_neg_of_pos (mul_pos hε (hp ..))).not_ge hd'

theorem heat_minimum (hL : 0 < L) (a b : ℝ) (hT : 0 ≤ T) {S : Set A}
    (hS : IsCompact S) {G : A → ℝ → Profile}
    (hg : Continuous (fun p : A × ℝ × U => G p.1 p.2.1 p.2.2))
    (h0 : ∀ z ∈ S, ∀ x, 0 ≤ G z 0 x)
    (hd : ∀ t ∈ Ioc 0 T, ∀ x, ∀ z ∈ S, IsMinOn (fun w => G w t x) S z →
      Tendsto (fun δ : ℝ => δ⁻¹ * (G z t x - evolve hL a b δ (G z (t-δ)) x))
        (𝓝[>] 0) (𝓝 0)) (z : A) (hz : z ∈ S) (ht : t ∈ Icc 0 T) (x : U) :
    0 ≤ G z t x := by
  let H := caloric hL a b
  have hp (s : ℝ) (y : U) : 0 < H s y := evolve_one hL a b s y
  suffices hh : ∀ ε : ℝ, 0 < ε → 0 ≤ G z t x / H t x + ε*t by
    have hlim : Tendsto (fun ε => G z t x / H t x + ε*t) (𝓝[>] 0) (𝓝 (G z t x / H t x)) := by
      simpa using (show Continuous (fun ε => G z t x / H t x + ε*t) by fun_prop).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
    have ht' := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => hh ε hε)
    simpa using (le_div_iff₀ (hp t x)).mp ht'
  intro ε hε
  let u (p : A × ℝ × U) := G p.1 p.2.1 p.2.2 / H p.2.1 p.2.2 + ε*p.2.1
  have hc : Continuous u := (hg.div
    (((caloric_cont hL a b).comp continuous_snd.fst).eval continuous_snd.snd)
    (fun p => (hp p.2.1 p.2.2).ne')).add (continuous_const.mul continuous_snd.fst)
  have hs := hS.prod (isCompact_Icc (a := (0:ℝ)) (b := T) |>.prod (isCompact_univ (X := U)))
  have hm : (z,t,x) ∈ S ×ˢ Icc (0:ℝ) T ×ˢ univ := ⟨hz,ht,mem_univ _⟩
  obtain ⟨⟨w,s,y⟩,⟨hw,hs,hy⟩,hmin⟩ := hs.exists_isMinOn ⟨_,hm⟩ hc.continuousOn
  refine le_trans ?_ (hmin hm)
  change 0 ≤ G w s y / H s y + ε*s
  change s ∈ Icc (0:ℝ) T at hs
  rcases hs.1.eq_or_lt with rfl|hs'
  · exact add_nonneg (div_nonneg (h0 _ hw _) (hp ..).le) (by simp)
  have hm' : IsMinOn (fun v => G v s y) S w := by
    intro v hv
    have h1 : G w s y / H s y + ε*s ≤ G v s y / H s y + ε*s :=
      hmin (show (v,s,y) ∈ S ×ˢ Icc (0:ℝ) T ×ˢ univ from ⟨hv,hs,hy⟩)
    exact (div_le_div_iff_of_pos_right (hp ..)).mp (le_of_add_le_add_right h1)
  exact (caloric_step hL a b (G w) hε hs' y (fun r hr p => hmin
    (show (w,r,p) ∈ S ×ˢ Icc (0:ℝ) T ×ˢ univ from
      ⟨hw,⟨hr.1,hr.2.trans hs.2⟩,mem_univ _⟩)) (hd s ⟨hs',hs.2⟩ y w hw hm')).elim

end KPZJT.Robin
