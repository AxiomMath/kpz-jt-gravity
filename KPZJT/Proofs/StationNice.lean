import KPZJT.Proofs.StationSlideCalculus
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


abbrev Scene := Profile → U → Point → ℝ

structure Nice (H : Scene) : Prop where
  cont : ∀ {α : Type} [TopologicalSpace α] {F : α → Profile} {X : α → U} {Z : α → Point},
    Continuous F → Continuous X → Continuous Z → (∀ i, Strict (F i)) →
      Continuous (fun i => H (F i) (X i) (Z i))
  growth : ∀ {ι : Type} {R : ℝ} {F : ι → Profile} (X : ι → U), 1 ≤ R → (∀ i, Fence R (F i)) →
    Grows (fun i => H (F i) (X i))

namespace Nice
variable {H J : Scene}

theorem const (c : ℝ) : Nice (fun _ _ _ => c) where
  cont _ _ _ _ := continuous_const
  growth _ _ _ := Grows.const c

theorem mul (h : Nice H) (k : Nice J) : Nice (fun f x z => H f x z * J f x z) where
  cont hf hx hz hp := (h.cont hf hx hz hp).mul (k.cont hf hx hz hp)
  growth X hr hf := (h.growth X hr hf).mul (k.growth X hr hf)

theorem add (h : Nice H) (k : Nice J) : Nice (fun f x z => H f x z + J f x z) where
  cont hf hx hz hp := (h.cont hf hx hz hp).add (k.cont hf hx hz hp)
  growth X hr hf := (h.growth X hr hf).add (k.growth X hr hf)

theorem sub (h : Nice H) (k : Nice J) : Nice (fun f x z => H f x z - J f x z) where
  cont hf hx hz hp := (h.cont hf hx hz hp).sub (k.cont hf hx hz hp)
  growth X hr hf := (h.growth X hr hf).sub (k.growth X hr hf)

theorem sq (h : Nice H) : Nice (fun f x z => H f x z ^ 2) where
  cont hf hx hz hp := (h.cont hf hx hz hp).pow 2
  growth X hr hf := (h.growth X hr hf).sq

theorem coeff (h : Nice H) (c : ℝ) : Nice (fun f x z => c * H f x z) :=
  (const c).mul h

theorem weighted (h : Nice H) (d e : ℝ) : Nice (fun f x z => charge d e x z * H f x z) where
  cont hf hx hz hp := ((charge_cont d e).comp (hx.prodMk hz)).mul (h.cont hf hx hz hp)
  growth X hr hf := (charge_grows d e X).mul (h.growth X hr hf)

theorem law (hL : 0 < L) (u v : ℝ) : Nice (fun _ _ => rho L u v) where
  cont _ _ hz _ := (rho_cont hL u v).comp hz
  growth _ _ _ := rho_grows hL u v

theorem value : Nice (fun f x _ => f x) where
  cont hf hx _ _ := hf.eval hx
  growth _ hr hf := Grows.bounded _ (fun i _ => ((ContinuousMap.norm_coe_le_norm _ _).trans (hf i).norm))

theorem pt : Nice (fun f x z => tail f z.1 x) where
  cont hf hx hz hp := tail_cont hf hz.fst hx hp
  growth X hr hf := Grows.bounded 1 (fun i z => by
    have h := tail_mem ((hf i).strict (zero_lt_one.trans_le hr)) z.1 (X i)
    exact abs_le.mpr ⟨(by linarith [h.1]),h.2⟩)

theorem qt : Nice (fun _ x z => tail 1 (-gap z) x) where
  cont _ hx hz _ := tail_cont continuous_const (hz.fst.sub hz.snd).neg hx (fun _ => strict_one)
  growth X _ _ := Grows.bounded 1 (fun i z => by
    have h := tail_mem strict_one (-gap z) (X i)
    exact abs_le.mpr ⟨(by linarith [h.1]),h.2⟩)

theorem inv_grows {ι : Type} {F : ι → Profile} {g : Point → Profile}
    (hr : 1 ≤ R) (hf : ∀ i, Fence R (F i)) (hg : ∀ z, ‖g z‖ ≤ size z) :
    Grows (fun i z => (mass (F i) (g z))⁻¹) := by
  have hr' : 0 < R := zero_lt_one.trans_le hr
  refine ⟨R+1,by positivity,fun i z => ?_⟩
  have h := overlap_low hr' (hf i) (g z)
  have hh := one_div_le_one_div_of_le (by positivity) h
  simp only [one_div,Real.exp_neg,mul_inv,inv_inv] at hh
  rw [abs_of_pos (inv_pos.mpr (mass_pos ((hf i).strict hr') _)),add_mul,one_mul,Real.exp_add]
  refine hh.trans ?_
  have hs : R ≤ Real.exp (R*size z) := by
    linarith [mul_le_mul_of_nonneg_left (size_one z) hr'.le,Real.add_one_le_exp (R*size z)]
  exact mul_le_mul hs (Real.exp_le_exp.mpr (hg z)) (Real.exp_pos _).le (Real.exp_pos _).le

theorem ip : Nice (fun f _ z => (mass f z.1)⁻¹) where
  cont hf _ hz hp := (mass_cont hf hz.fst).inv₀ fun i => (mass_pos (hp i) _).ne'
  growth _ hr hf := inv_grows (g := Prod.fst) hr hf (fun z => by
    unfold size
    linarith [norm_nonneg z.2])

theorem iq : Nice (fun _ _ z => (mass 1 (-gap z))⁻¹) where
  cont _ _ hz _ := (mass_cont continuous_const (hz.fst.sub hz.snd).neg).inv₀
    fun _ => (mass_pos strict_one _).ne'
  growth _ _ _ := inv_grows (g := fun z => -gap z) le_rfl (fun i =>
    ⟨by simp,fun _ => by simp⟩) (fun z => by
      rw [norm_neg]
      exact (norm_sub_le _ _).trans (by unfold size;linarith))

theorem pd : Nice (fun f x z => dens f z.1 x) := by
  have he : Nice (fun _ x z => Real.exp (z.1 x)) := by
    simpa only [charge,one_mul,zero_mul,add_zero,mul_one] using (const 1).weighted 1 0
  exact ip.mul (value.mul he)

theorem qd : Nice (fun _ x z => dens 1 (-gap z) x) := by
  have he : Nice (fun _ x z => Real.exp ((-gap z) x)) := by
    have h (z : Point) (x : U) : (-gap z) x = -z.1 x + z.2 x := by
      simp only [gap,ContinuousMap.neg_apply,ContinuousMap.sub_apply];ring
    simpa only [h,charge,one_mul,neg_one_mul,mul_one] using (const 1).weighted (-1) 1
  simpa only [dens,ContinuousMap.one_apply,one_mul] using iq.mul he

end Nice
end Station
end KPZJT.Robin
