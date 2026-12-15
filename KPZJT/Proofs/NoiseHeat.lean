import KPZJT.Proofs.NoiseSeries
import KPZJT.Proofs.RobinAction
import KPZJT.Proofs.RobinParseval
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T a b : ℝ} {r : U}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem act_cont_vary (hL : 0 < L) (a b : ℝ) {α : Type*} [TopologicalSpace α]
    {t : α → ℝ} {f : α → C(U,E)} {x : α → U}
    (ht : Continuous t) (hf : Continuous f) (hx : Continuous x) :
    Continuous (fun p => act (K L a b) (t p) (f p) (x p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let R := |t p| + 1
  have hr : t p < R := by unfold R; linarith [le_abs_self (t p)]
  obtain ⟨C,hC,h⟩ := act_bd (E := E) hL a b (show 0 < R by unfold R; positivity)
  have h1 := (act_cont hL a b (f p)).tendsto (t p,x p) |>.comp
    ((ht.tendsto p).prodMk_nhds (hx.tendsto p))
  have h2 : Tendsto (fun q => act (K L a b) (t q) (f q - f p) (x q)) (𝓝 p) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := (tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto p)).const_mul C
    rw [mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [(ht.tendsto p).eventually_lt_const hr] with q hq
    exact h _ hq.le _ _
  simp_rw [act_sub (good_K hL a b).reg] at h2
  unfold ContinuousAt
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h2.add h1

theorem intU_submodule (P : Submodule ℝ E) (hP : IsClosed (P : Set E))
    {f : U → E} (hf : Continuous f) (h : ∀ x, f x ∈ P) : (∫ x, f x) ∈ P := by
  let : CompleteSpace P := @IsClosed.completeSpace_coe _ _ _ _ hP
  let g (x : U) : P := ⟨f x,h x⟩
  have hi := intU (f := g) (hf.subtype_mk h)
  exact (P.subtypeL.integral_comp_comm hi).symm ▸ (show P.subtypeL (∫ x, g x) ∈ P from
    (∫ x, g x).property)

theorem act_mem (P : Submodule ℝ E) (hP : IsClosed (P : Set E))
    {F : Heat} (hF : Regular F) (t : ℝ) (f : C(U,E)) (hf : ∀ y, f y ∈ P) (x : U) :
    act F t f x ∈ P := by
  unfold act
  split
  · exact intU_submodule P hP ((hF.spatial ‹_› x).smul f.continuous)
      (fun y => P.smul_mem _ (hf y))
  exact hf _

abbrev Field (T : ℝ) := C(U × U,D T)

def Predict {T : ℝ} (Z : Field T) := ∀ s y, Z (s,y) ∈ chaos T s

def channel (Z : Field T) (k : ℕ) (s : U) : C(U,D T) :=
  ⟨fun y => mode k y • Z (s,y),(mode_cont _).smul (Z.continuous.comp
    (continuous_const.prodMk continuous_id))⟩

theorem channel_cont (Z : Field T) (k : ℕ) : Continuous (channel Z k) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (((mode_cont k).comp continuous_snd).smul Z.continuous)

def packet (hL : 0 < L) (a b : ℝ) {Z : Field T} (hZ : Predict Z) (r x : U) : Band T r :=
  ⟨fun k s => (Real.sqrt L)⁻¹ • act (K L a b) (T*((r:ℝ)-s)) (channel Z k s) x,
    fun k => (continuous_const (y := (Real.sqrt L)⁻¹)).smul
      (act_cont_vary hL a b (t := fun s : U => T*((r:ℝ)-s)) (by fun_prop) (channel_cont Z k) (continuous_const (y := x))),
    fun k s _ => (chaos T s).smul_mem _
      (act_mem _ (chaos_closed T s) (good_K hL a b).reg _ (channel Z k s)
        (fun y => (chaos T s).smul_mem _ (hZ s y)) _)⟩

def profileAt (Z : Field T) (s : U) (y : U) := (Z (s,y)).1

theorem profileAt_cont (Z : Field T) (s : U) : Continuous (profileAt Z s) :=
  (Z.continuous.comp (continuous_const.prodMk continuous_id)).fst

theorem packet_coeff (hL : 0 < L) (a b : ℝ) {Z : Field T} (hZ : Predict Z) (r x : U)
    (s : U) (ht : 0 < T*((r:ℝ)-s)) (k : ℕ) :
    (packet hL a b hZ r x).hi.coeff k s =
      fourier (fun y => ((Real.sqrt L)⁻¹ * K L a b (T*((r:ℝ)-s)) x y) • profileAt Z s y) k := by
  let p := ContinuousLinearMap.fst ℝ (H T) (H T)
  change (Real.sqrt L)⁻¹ • p (act (K L a b) (T*((r:ℝ)-s)) (channel Z k s) x) = _
  rw [act_pos ht,← p.integral_comp_comm (act_int (good_K hL a b).reg ht _ _),
    ← integral_smul,fourier]
  apply integral_congr_ae
  filter_upwards with y
  simp only [channel,ContinuousMap.coe_mk,map_smul,smul_smul]
  rw [mul_comm (mode k y),mul_assoc _ _ (mode k y)]
  rfl

theorem packet_data (hL : 0 < L) (a b : ℝ) (hT : 0 < T) {Z : Field T} (hZ : Predict Z)
    (r x : U) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) r) (k : ℕ) :
    (packet hL a b hZ r x).hi.data k s =
      fourier (fun y => ((Real.sqrt L)⁻¹ * K L a b (T*((r:ℝ)-s)) x y) •
        profileAt Z (clamp s) y) k := by
  have h : s ∈ cut r := ⟨hs.1,hs.2.le⟩
  rw [Signal.data,indicator_of_mem (show s ∈ cut (packet hL a b hZ r x).hi.r from h),
    Function.comp_apply,packet_coeff hL a b hZ r x _ (by rw [clamp_val h];exact mul_pos hT (sub_pos.mpr hs.2)),clamp_val h]

theorem packet_off (hL : 0 < L) (a b : ℝ) {Z : Field T} (hZ : Predict Z)
    (r x : U) {s : ℝ} (hs : s ∉ cut r) (k : ℕ) : (packet hL a b hZ r x).hi.data k s = 0 :=
  indicator_of_notMem hs _

end KPZJT.Robin
