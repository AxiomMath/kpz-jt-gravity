import KPZJT.Proofs.NoiseSlope
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open Complex (I)

abbrev Motion := ℝ → State

variable {L : ℝ}

def Turn (hL : 0 < L) (a b : ℝ) (G : Motion) (t : ℝ) (p q : ℝ → ℝ) (V : U → ℝ) :=
  ∃ D : State, Tendsto (fun δ => δ⁻¹ • (G (q δ) - evolve hL a b δ (G (p δ))))
    (𝓝[>] (0:ℝ)) (𝓝 D) ∧ ∀ x, D x = (I * V x) * G t x

def LeftTurn (hL : 0 < L) (a b : ℝ) (G : Motion) (t : ℝ) :=
  Turn hL a b G t (fun δ => t-δ) (fun _ => t)

def RightTurn (hL : 0 < L) (a b : ℝ) (G : Motion) (t : ℝ) :=
  Turn hL a b G t (fun _ => t) (fun δ => t+δ)

variable {T a b t : ℝ} {X : RV} {d : ℕ} {v : Control} {c : ℕ → ℝ} {F : Wave}

def travel (T : ℝ) (F : Wave) (t : ℝ) := atTime F (t/T)

theorem travel_cont (T : ℝ) (F : Wave) : Continuous (travel T F) :=
  (atTime_cont F).comp (continuous_id.div_const _)

theorem Formula.turn (h : Formula L a b T d v F) (hL : 0 < L) (hT : 0 < T)
    (hv : Drive d X v) {p q : ℝ → ℝ} (hp : Tendsto p (𝓝[>] 0) (𝓝 t))
    (hq : Tendsto q (𝓝[>] 0) (𝓝 t)) (he : ∀ δ, q δ-p δ=δ)
    (hh : ∀ᶠ δ in 𝓝[>] 0, 0 ≤ p δ ∧ p δ < q δ ∧ q δ ≤ T ∧
      ∀ z ∈ Ioo (p δ/T) (q δ/T), ∀ k, v k z = c k) :
    Turn hL a b (travel T F) t p q (drift L c) := by
  have hm := h.limit hL hT hv (hp.div_const T) (hq.div_const T)
    (hh.mono fun δ hδ => ⟨div_nonneg hδ.1 hT.le,div_lt_div_of_pos_right hδ.2.1 hT,
      (div_le_one hT).mpr hδ.2.2.1⟩) (c := c) (hh.mono fun _ hδ => hδ.2.2.2)
  refine ⟨T⁻¹ • forceSum L T d c F (t/T),?_,?_⟩
  · apply (hm.const_smul T⁻¹).congr'
    filter_upwards with δ
    simp only [travel,← sub_div,he,mul_div_cancel₀ _ hT.ne',smul_smul,
      inv_div,← mul_div_assoc,inv_mul_cancel₀ hT.ne',one_div]
  obtain ⟨δ,hδ⟩ := hh.exists
  have hc := local_off (div_lt_div_of_pos_right hδ.2.1 hT) hv hδ.2.2.2
  intro x
  rw [ContinuousMap.smul_apply,forceSum_apply L T hc,Complex.real_smul,Complex.ofReal_inv,travel]
  have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

theorem Formula.left (h : Formula L a b T d v F) (hL : 0 < L) (hT : 0 < T)
    (hv : Drive d X v) (ht : t ∈ Ioc 0 T) (hc : leftSlope T X t c) :
    LeftTurn hL a b (travel T F) t (drift L c) := by
  have hh := hv.local_left hT ht
  rw [leftSlope_unique hc (hh.slope hv hT)]
  exact h.turn hL hT hv (by simpa using (tendsto_const_nhds (x := t)).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))))
    tendsto_const_nhds (fun _ => sub_sub_cancel ..) hh

theorem Formula.right (h : Formula L a b T d v F) (hL : 0 < L) (hT : 0 < T)
    (hv : Drive d X v) (ht : t ∈ Ico 0 T) (hc : rightSlope T X t c) :
    RightTurn hL a b (travel T F) t (drift L c) := by
  obtain ⟨c',hh⟩ := hv.local_right hT ht
  rw [rightSlope_unique hc (hh.slope hv hT)]
  exact h.turn hL hT hv tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := t)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))))
    (fun _ => add_sub_cancel_left ..) hh

theorem Turn.eval {hL : 0 < L} {G : Motion} {p q : ℝ → ℝ} {V : U → ℝ}
    (h : Turn hL a b G t p q V) (x : U) :
    Tendsto (fun δ : ℝ => (δ:ℂ)⁻¹ * (G (q δ) x - evolve hL a b δ (G (p δ)) x))
      (𝓝[>] 0) (𝓝 (I*V x*G t x)) := by
  obtain ⟨D,hD,he⟩ := h
  rw [← he]
  simpa only [Function.comp_def,ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,Complex.real_smul,Complex.ofReal_inv] using
    (((ContinuousMap.evalCLM ℝ (M := ℂ) x).continuous.tendsto D).comp hD)

def motion (T : ℝ) (X : RV) (Z : SHEField) (t : ℝ) (x : U) :=
  test T X (fun ω => Z ω (posTime T t) x)

variable {f : Profile} {Z : SHEField}

def Stable.motion (h : Stable L a b T f Z) (hx : Cyl X) :=
  travel T (h.wave hx.linear)

theorem Stable.motion_apply (h : Stable L a b T f Z) (hx : Cyl X) (t : ℝ) (x : U) :
    h.motion hx t x = Robin.motion T X Z t x := rfl

theorem Stable.motion_cont (h : Stable L a b T f Z) (hx : Cyl X) : Continuous (h.motion hx) :=
  travel_cont ..

theorem Stable.motion_left (h : Stable L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    (hx : Cyl X) (ht : t ∈ Ioc 0 T) (hc : leftSlope T X t c) :
    LeftTurn hL a b (h.motion hx) t (drift L c) := by
  obtain ⟨d,v,hv⟩ := hx
  exact (h.formula hL hT hv).left hL hT hv ht hc

theorem Stable.motion_right (h : Stable L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    (hx : Cyl X) (ht : t ∈ Ico 0 T) (hc : rightSlope T X t c) :
    RightTurn hL a b (h.motion hx) t (drift L c) := by
  obtain ⟨d,v,hv⟩ := hx
  exact (h.formula hL hT hv).right hL hT hv ht hc

end KPZJT.Robin
