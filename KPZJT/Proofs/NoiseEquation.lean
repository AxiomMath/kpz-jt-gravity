import KPZJT.Proofs.NoiseRaw
import KPZJT.Proofs.NoiseIntegral
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T : ℝ} {r s : U}

def component (L a b T : ℝ) (Z : SHEField) (r x : U) (k : ℕ) (s : U) (ω : Ω) :=
  ∫ y, K L a b (T*((r:ℝ)-s)) x y * Z ω s y * (mode k y / Real.sqrt L)

def modeSum (L a b T : ℝ) (Z : SHEField) (r x : U) (k n : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range n, component L a b T Z r x k (grid r n j) ω *
    inc k (grid r n j) (grid r n (j+1)) ω

def Equation (L a b T : ℝ) (f : Profile) (Z : SHEField) :=
  Measurable Z ∧
  (∀ r : U, ∃ g : Ω → Profile, Measurable[noisePast r] g ∧
    (fun ω => Z ω r) =ᵐ[noiseLaw T] g) ∧
  ((fun ω => Z ω 0) =ᵐ[noiseLaw T] fun _ => f) ∧
  ∀ r x : U, 0 < (r:ℝ) → ∃ I : ℕ → Ω → ℝ,
    (∀ k, MeanSquareLimit (noiseLaw T) (modeSum L a b T Z r x k) (I k)) ∧
    MeanSquareLimit (noiseLaw T) (fun m ω => ∑ k ∈ Finset.range m, I k ω)
      (fun ω => Z ω r x - start L a b T f (r,x))

def expInitial (h : AnchoredProfile) : Profile := ⟨fun x => Real.exp (h.1 x),h.1.continuous.rexp⟩

theorem modeSum_eq (hL : 0 < L) (u v T : ℝ) (Z : SHEField) (r x : U) (k : ℕ) :
    modeSum L (robinSlopes u v).1 (-(robinSlopes u v).2) T Z r x k =
      walshModeSum L u v T Z r x k := by
  funext n ω
  unfold modeSum walshModeSum
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [component,inc,Nat.cast_add,Nat.cast_one,grid,K_eq,mode_noise hL,← mul_assoc,← integral_const_mul]

theorem start_eq (L u v : ℝ) (hT : 0 < T) (h : AnchoredProfile) (hr : 0 < (r:ℝ)) (x : U) :
    start L (robinSlopes u v).1 (-(robinSlopes u v).2) T (expInitial h) (r,x) =
      robinInitial L u v T h r x := by
  simp only [start,act_pos (mul_pos hT hr),K_eq,expInitial,ContinuousMap.coe_mk,
    smul_eq_mul,robinInitial,← integral_const_mul,mul_assoc]

theorem mild_iff (hL : 0 < L) (u v : ℝ) (hT : 0 < T) (h : AnchoredProfile) (Z : SHEField) :
    IsRobinMild L u v T h Z ↔
    Equation L (robinSlopes u v).1 (-(robinSlopes u v).2) T (expInitial h) Z ∧
    ∀ᵐ ω ∂noiseLaw T, ∀ r x, 0 < Z ω r x := by
  constructor
  · rintro ⟨hm,ha,hp,hl⟩
    refine ⟨⟨hm,ha,hp.mono fun ω hω => ContinuousMap.ext hω.1,fun r x hr => ?_⟩,
      hp.mono fun _ h => h.2⟩
    simp_rw [modeSum_eq hL,start_eq L u v hT h hr]
    exact hl r x hr
  rintro ⟨⟨hm,ha,h0,hl⟩,hp⟩
  refine ⟨hm,ha,?_,fun r x hr => ?_⟩
  · filter_upwards [h0,hp] with ω hω hω'
    exact ⟨fun x => DFunLike.congr_fun hω x,hω'⟩
  simpa only [modeSum_eq hL,start_eq L u v hT h hr] using hl r x hr

theorem meanSquare {X : ℕ → H T} {Y : H T} (h : Tendsto X atTop (𝓝 Y)) :
    MeanSquareLimit (noiseLaw T) (fun n ω => X n ω) Y := by
  refine ⟨Lp.memLp _,Eventually.of_forall fun n => Lp.memLp _,?_⟩
  simp_rw [(sq_int _ _).2]
  simpa using (tendsto_iff_dist_tendsto_zero.mp h).pow 2

theorem grid_lt (hr : 0 < (r:ℝ)) {n j : ℕ} (hj : j ∈ Finset.range n) :
    (grid r n j:ℝ) < r := by
  have h := Finset.mem_range.mp hj
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt h
  rw [grid_val r h.le,div_lt_iff₀ hn,mul_comm]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast h) hr

theorem component_ae (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile)
    (r x : U) (k : ℕ) (s : U) (hs : (s:ℝ) < r) :
    (packet hL a b (solve hL a b hT f).property r x).lo.coeff k s =ᵐ[noiseLaw T]
      component L a b T (process hL a b hT f) r x k s := by
  let Z := solve hL a b hT f
  let p := ContinuousLinearMap.snd ℝ (H T) (H T)
  let t := T*((r:ℝ)-s)
  have ht : 0 < t := mul_pos hT (sub_pos.mpr hs)
  let G (y : U) := (Real.sqrt L)⁻¹ • p (K L a b t x y • channel Z.val k s y)
  let g (y : U) (ω : Ω) := K L a b t x y * process hL a b hT f ω s y * (mode k y / Real.sqrt L)
  have hi := act_int (good_K hL a b).reg ht (channel Z.val k s) x
  have hiG : Integrable G := (p.integrable_comp hi).smul (Real.sqrt L)⁻¹
  have he : (packet hL a b Z.property r x).lo.coeff k s = ∫ y, G y := by
    change (Real.sqrt L)⁻¹ • p (act (K L a b) t (channel Z.val k s) x) = _
    unfold G
    rw [act_pos ht,integral_smul,p.integral_comp_comm hi]
  have hm : Measurable (Function.uncurry g) := by
    have hk := (Regular.spatial (good_K hL a b).reg ht x).measurable
    have hw := (mode_cont k).measurable
    have hp := (ContinuousMap.measurable_eval s).comp (process_meas hL a b hT f)
    have hm : Measurable (fun z : U × Ω => process hL a b hT f z.2 s z.1) :=
      (continuous_eval (F := Profile)).measurable.comp ((hp.comp measurable_snd).prodMk measurable_fst)
    exact ((hk.comp measurable_fst).mul hm).mul ((hw.comp measurable_fst).div_const _)
  rw [he]
  refine (integral_representative hiG hm ?_).1
  intro y
  have hG : G y = ((Real.sqrt L)⁻¹ * (K L a b t x y * mode k y)) •
      evalField hL a b hT f (s,y) := by
    simp only [G,channel,ContinuousMap.coe_mk,map_smul,smul_smul]
    rfl
  rw [hG]
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [process_ae hL a b hT f s y] with ω hω
  simp only [Pi.smul_apply,smul_eq_mul,g,hω]
  ring

end KPZJT.Robin
