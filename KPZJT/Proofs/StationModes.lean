import KPZJT.Proofs.StationIsometry
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {Z : Field T}

theorem evolve_exchange {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hL : 0 < L) (a b t : ℝ) (w : Profile) (f : C(U,E)) :
    (∫ x, w x • evolve hL a b t f x) = ∫ y, evolve hL a b t w y • f y := by
  by_cases ht : 0 < t
  · let F (x y : U) := w x • (K L a b t x y • f y)
    have hc : Continuous (Function.uncurry F) :=
      (w.continuous.comp continuous_fst).smul ((K_cont hL a b ht).smul (f.continuous.comp continuous_snd))
    simp only [evolve_apply,act_pos ht,← integral_smul,← integral_smul_const]
    refine (uswap hc).trans ?_
    apply integral_congr_ae
    filter_upwards with y
    apply integral_congr_ae
    filter_upwards with x
    simp only [F,smul_eq_mul,smul_smul,K_symm hL a b ht x y,mul_comm (w x)]
  simp [evolve_apply,act,ht]

def low (hL : 0 < L) (a b : ℝ) (hZ : Predict Z) (x : U) := (packet hL a b hZ 1 x).lo

def intensity (hL : 0 < L) (a b : ℝ) (w : Profile) (Z : Field T) (s y : U) :=
  ((Real.sqrt L)⁻¹ * evolve hL a b (T*(1-s)) w y) • (Z (s,y)).2

theorem intensity_cont (hL : 0 < L) (a b : ℝ) (w : Profile) (Z : Field T) :
    Continuous (Function.uncurry (intensity hL a b w Z)) :=
  (continuous_const.mul (act_cont_vary hL a b (t := fun p : U × U => T*(1-p.1.val))
    (by fun_prop) (continuous_const (y := w)) continuous_snd)).smul Z.continuous.snd

theorem low_cont (hL : 0 < L) (a b : ℝ) (hZ : Predict Z) (k : ℕ) :
    Continuous (fun p : U × U => (low hL a b hZ p.1).coeff k p.2) := by
  exact ((continuous_const (y := (Real.sqrt L)⁻¹)).smul
    (act_cont_vary hL a b (t := fun p : U × U => T*(1-p.2.val)) (by fun_prop)
      ((channel_cont Z k).comp continuous_snd) continuous_fst)).snd

theorem low_int (hL : 0 < L) (a b : ℝ) (hZ : Predict Z) (w : Profile) (s : U) (k : ℕ) :
    (∫ x, w x • (low hL a b hZ x).coeff k s) = fourier (intensity hL a b w Z s) k := by
  let f : C(U,H T) := ⟨fun y => (channel Z k s y).2,(channel Z k s).continuous.snd⟩
  let p := ContinuousLinearMap.snd ℝ (H T) (H T)
  have he (x : U) : (low hL a b hZ x).coeff k s =
      (Real.sqrt L)⁻¹ • evolve hL a b (T*(1-s)) f x :=
    congrArg ((Real.sqrt L)⁻¹ • ·) (evolve_map hL a b (T*(1-s)) p (channel Z k s) f (fun _ => rfl) x)
  simp_rw [he,smul_comm (w _) (Real.sqrt L)⁻¹,integral_smul,evolve_exchange,← integral_smul]
  unfold fourier
  apply integral_congr_ae
  filter_upwards with y
  change _ • (_ • (mode k y • (Z (s,y)).2)) = _
  simp only [intensity,smul_smul]
  congr 1
  ring

theorem low_cov (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z)
    (w : Profile) (k l : ℕ) (x y : U) :
    inner ℝ (w x • (low hL a b hZ x).out k) (w y • (low hL a b hZ y).out l) =
      (if k = l then T else 0) * ∫ s, inner ℝ (w x • (low hL a b hZ x).coeff k s)
        (w y • (low hL a b hZ y).coeff l s) := by
  let F := low hL a b hZ x
  let G := low hL a b hZ y
  have he : inner ℝ (F.out k) (G.out l) =
      (if k = l then T else 0) * ∫ s, inner ℝ (F.coeff k s) (G.coeff l s) := by
    rw [unit_int,Signal.out,Signal.out,integralW_inner hT.le k l (F.cont k) (G.cont l)
      (F.timed k) (G.timed l),show F.r = 1 from rfl,show G.r = 1 from rfl,min_self]
    rfl
  simp only [real_inner_smul_left,real_inner_smul_right,integral_const_mul]
  rw [he]
  ring



def varField (hL : 0 < L) (a b : ℝ) (w : Profile) (Z : Field T) :=
  ∫ s, ∫ y, ‖intensity hL a b w Z s y‖^2

theorem walsh_var (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z) (w : Profile) :
    ‖∫ x, w x • (walsh hL a b hZ (1,x)).2‖^2 = T * varField hL a b w Z := by
  have hc := intensity_cont hL a b w Z
  refine integrated_series
    (X := fun k x => w x • (low hL a b hZ x).out k)
    (Y := fun k x s => w x • (low hL a b hZ x).coeff k s)
    (fun k => (w.continuous.comp continuous_fst).smul (low_cont hL a b hZ k))
    (w.continuous.smul ((walsh_cont hL a b hT hZ).comp (continuous_const.prodMk continuous_id)).snd)
    (fun x => ((packet hL a b hZ 1 x).snd hT.le
      (packet_summable hL a b hT hZ 1 x)).const_smul (w x))
    (low_cov hL a b hT hZ w)
    (e := fun s => ∫ y, ‖intensity hL a b w Z s y‖^2)
    (intU (cint (hc.norm.pow 2))) ?_
  intro s
  simp_rw [low_int hL a b hZ w s]
  exact mode_parseval ⟨_,hc.comp (continuous_const.prodMk continuous_id)⟩

end Station
end KPZJT.Robin
