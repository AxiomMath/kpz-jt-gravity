import KPZJT.Proofs.NoiseBilinear
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L a b T : ℝ} {X : RV} {Z : SHEField} {f : Profile}

theorem moving_deriv {hL : 0 < L} {F G : Motion} {q t : ℝ} {V : U → ℝ}
    (hf : Continuous F) (hl : LeftTurn hL a b F (q-t) V)
    (hr : RightTurn hL a b G t V) :
    HasDerivWithinAt (fun s => bil (F (q-s)) (G s)) 0 (Ici t) t := by
  obtain ⟨A,ha,he⟩ := hl
  obtain ⟨B,hb,hb'⟩ := hr
  have hx : bil B (F (q-t)) = bil A (G t) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [he,hb']
    ring
  have ht : Tendsto (fun δ => F (q-t-δ)) (𝓝[>] (0:ℝ)) (𝓝 (F (q-t))) := by
    simpa using (show Continuous (fun δ => F (q-t-δ)) from hf.comp (continuous_const.sub continuous_id)).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hi := ((bil_cont.tendsto _).comp (hb.prodMk_nhds ht)).sub
    ((bil_cont.tendsto _).comp (ha.prodMk_nhds (tendsto_const_nhds (x := G t))))
  dsimp only [Function.comp_apply] at hi
  rw [hx,sub_self] at hi
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hd : Tendsto (fun s => s-t) (𝓝[Ici t \ {t}] t) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun s => s-t) by fun_prop).continuousWithinAt
        (x := t) (s := Ici t \ {t})).tendsto
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr (lt_of_le_of_ne hs.1 (Ne.symm hs.2))
  apply (hi.comp hd).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp := sub_pos.mpr (lt_of_le_of_ne (show t ≤ s from hs.1) (Ne.symm hs.2))
  simp only [Function.comp_apply,bil_scale,bil_sub,add_sub_cancel,
    show q-t-(s-t) = q-s by ring,slope_def_module,Complex.real_smul]
  rw [bil_move hL a b hp (G t) (F (q-s)),bil_swap (G s) (F (q-s))]
  ring

theorem moving_bil {hL : 0 < L} {F G : Motion} {p q : ℝ} (hpq : p ≤ q)
    (hf : Continuous F) (hg : Continuous G)
    (hd : ∀ s ∈ Ioc p q, ∃ V, LeftTurn hL a b F s V ∧ RightTurn hL a b G (q-s) V) :
    bil (F q) (G 0) = bil (F p) (G (q-p)) := by
  let H (s : ℝ) := bil (F (q-s)) (G s)
  have hc : Continuous H := bil_cont.comp
    ((hf.comp ((continuous_const (y := q)).sub continuous_id)).prodMk hg)
  have he : ∀ s ∈ Ico 0 (q-p), HasDerivWithinAt H 0 (Ici s) s := by
    intro s hs
    obtain ⟨V,hV,hh⟩ := hd (q-s) ⟨by linarith [hs.2],sub_le_self _ hs.1⟩
    rw [sub_sub_cancel] at hh
    exact moving_deriv hf hV hh
  simpa only [H,sub_zero,sub_sub_cancel] using
    (constant_of_has_deriv_right_zero hc.continuousOn he (q-p) ⟨sub_nonneg.mpr hpq,le_rfl⟩).symm

theorem Stable.motion_zero (h : Stable L a b T f Z) (hx : Cyl X) :
    h.motion hx 0 = mass T X • liftReal f := by
  ext1 x
  rw [h.motion_apply,Robin.motion,posTime_zero,test,ContinuousMap.smul_apply,smul_eq_mul,mass,
    liftReal_apply,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [h.1.2.2.1] with ω hw
  rw [hw]

end KPZJT.Robin
