import KPZJT.Proofs.NoiseWeight
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T k M : ℝ}

abbrev Paths (T : ℝ) := {Z : Field T // Predict Z}

theorem pred_closed (T : ℝ) : IsClosed {Z : Field T | Predict Z} := by
  simp only [Predict,setOf_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun y =>
    (chaos_closed T s).preimage (ContinuousMap.evalCLM ℝ (M := D T) (s,y)).continuous

def empty (T : ℝ) : Paths T := ⟨0,fun s _ => (chaos T s).zero_mem⟩

def scalePath (w : U → ℝ) (hw : Continuous w) (Z : Paths T) : Paths T :=
  ⟨⟨fun p => w p.1 • Z.val p,(hw.comp continuous_fst).smul Z.val.continuous⟩,
    fun s y => (chaos T s).smul_mem _ (Z.property s y)⟩

def up (k : ℝ) (Z : Paths T) :=
  scalePath (T := T) (fun s => grow k (T*s)) (by unfold grow;fun_prop) Z

def down (k : ℝ) (Z : Paths T) :=
  scalePath (T := T) (fun s => (grow k (T*s))⁻¹)
    ((by unfold grow; fun_prop : Continuous (fun s : U => grow k (T*s))).inv₀
      (fun _ => (grow_pos ..).ne')) Z

theorem up_down (k : ℝ) (Z : Paths T) : up k (down k Z) = Z := by
  apply Subtype.ext
  ext1 p
  exact smul_inv_smul₀ (grow_pos k (T*p.1)).ne' _

theorem up_close (k : ℝ) (Z Y : Paths T) :
    Close k (dist Z Y) (up k Z).val (up k Y).val := by
  intro s y
  change ‖grow k (T*s) • Z.val (s,y) - grow k (T*s) • Y.val (s,y)‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (grow_pos ..).le,mul_comm,← dist_eq_norm_sub]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.dist_apply_le_dist _) (grow_pos ..).le

theorem down_le {Z Y : Paths T} (hM : 0 ≤ M) (h : Close k M Z.val Y.val) :
    dist (down k Z) (down k Y) ≤ M := by
  rw [Subtype.dist_eq,ContinuousMap.dist_le hM]
  rintro ⟨s,y⟩
  change dist ((grow k (T*s))⁻¹ • Z.val (s,y)) ((grow k (T*s))⁻¹ • Y.val (s,y)) ≤ M
  have hp := grow_pos k (T*s)
  rw [dist_eq_norm_sub,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hp,mul_comm]
  exact h s y

theorem up_bound (hT : 0 < T) (k : ℝ) (Z Y : Paths T) :
    dist (up k Z) (up k Y) ≤ dist Z Y * grow k T := by
  have hg := grow_pos k T
  rw [Subtype.dist_eq,ContinuousMap.dist_le (by positivity)]
  rintro ⟨s,y⟩
  rw [dist_eq_norm_sub]
  exact (up_close k Z Y s y).trans (mul_le_mul_of_nonneg_left
    (grow_mono k (mul_le_of_le_one_right hT.le s.property.2)) dist_nonneg)

def diag (T c : ℝ) : D T := c • (det T 1,det T 1)

theorem diag_mem (T c : ℝ) (s : U) : diag T c ∈ chaos T s :=
  (chaos T s).smul_mem _ (det_mem T 1 s)

theorem diag_sub (T c d : ℝ) : diag T c - diag T d = diag T (c-d) := (sub_smul ..).symm

theorem diag_norm (T c : ℝ) : ‖diag T c‖ = ‖c‖ := by
  simp [diag,norm_smul,Prod.norm_def,det_norm]

theorem diag_ae (T c : ℝ) : (diag T c).2 =ᵐ[noiseLaw T] fun _ => c := by
  refine (Lp.coeFn_smul c (det T 1)).trans ?_
  filter_upwards [det_ae T 1] with ω hω
  simp [hω]

def start (L a b T : ℝ) (f : Profile) (p : U × U) := act (K L a b) (T*p.1) f p.2

theorem start_cont (hL : 0 < L) (a b T : ℝ) (f : Profile) :
    Continuous (start L a b T f) := (act_cont hL a b f).comp
      (show Continuous (fun p : U × U => (T*p.1,p.2)) by fun_prop)

def update (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (Z : Paths T) : Paths T :=
  ⟨⟨fun p => diag T (start L a b T f p) + walsh hL a b Z.property p,
    ((start_cont hL a b T f).smul continuous_const).add
      (walsh_cont hL a b hT Z.property)⟩,fun s y => (chaos T s).add_mem
      (diag_mem T _ _) (walsh_mem hL a b hT Z.property s y)⟩

def picard (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (k : ℝ) (f : Profile) (Z : Paths T) :=
  down k (update hL a b hT f (up k Z))

theorem picard_contract (hL : 0 < L) (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ k, 0 < k ∧ ∀ T (hT : 0 < T), T ≤ R → ∀ f : Profile,
      ContractingWith (1/2) (picard hL a b hT k f) := by
  obtain ⟨k,hk,h⟩ := walsh_weight hL a b hR
  refine ⟨k,hk,fun T hT hTR f => ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩⟩
  intro Z Y
  rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,one_div,inv_mul_eq_div]
  apply down_le (by positivity)
  intro s y
  change ‖(diag _ _ + _) - (diag _ _ + _)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  exact h _ hT hTR _ _ dist_nonneg (up_close k Z Y) s y

end KPZJT.Robin
