import KPZJT.Proofs.StationShift
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


def size (z : Point) := 1 + ‖z.1‖ + ‖z.2‖

theorem size_one (z : Point) : 1 ≤ size z := by unfold size; linarith [norm_nonneg z.1,norm_nonneg z.2]

theorem size_pos (z : Point) : 0 < size z := zero_lt_one.trans_le (size_one z)

theorem size_int (L c : ℝ) : Integrable (fun z => Real.exp (c * size z)) (layerLaw L) := by
  have h := wiener_exp_norm L 1 c
  refine ((h.mul_prod h).const_mul (Real.exp c)).congr ?_
  filter_upwards with z
  simp only [size,← Real.exp_add]
  congr 1
  ring

variable {ι κ : Type*} {F G : ι → Point → ℝ}

def Grows (F : ι → Point → ℝ) := ∃ c : ℝ, 0 ≤ c ∧ ∀ i z, |F i z| ≤ Real.exp (c * size z)

theorem Grows.bounded (c : ℝ) (h : ∀ i z, |F i z| ≤ c) : Grows F := by
  refine ⟨|c|,abs_nonneg _,fun i z => (h i z).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (size_one z) (abs_nonneg c)
  linarith [Real.add_one_le_exp (|c| * size z),le_abs_self c]

theorem Grows.const (c : ℝ) : Grows (fun (_ : ι) (_ : Point) => c) :=
  Grows.bounded |c| (fun _ _ => le_rfl)

theorem Grows.mul (h : Grows F) (k : Grows G) : Grows (fun i z => F i z * G i z) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨a+b,by positivity,fun i z => ?_⟩
  rw [abs_mul,add_mul,Real.exp_add]
  exact mul_le_mul (h i z) (k i z) (abs_nonneg _) (Real.exp_pos _).le

theorem Grows.add (h : Grows F) (k : Grows G) : Grows (fun i z => F i z + G i z) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨1+(a+b),by positivity,fun i z => ?_⟩
  rw [add_mul,one_mul,Real.exp_add]
  have hs := size_one z
  have hz := size_pos z
  refine (abs_add_le ..).trans ((add_le_add (h i z) (k i z)).trans ?_)
  have h1 : Real.exp (a*size z) ≤ Real.exp ((a+b)*size z) := by gcongr; linarith
  have h2 : Real.exp (b*size z) ≤ Real.exp ((a+b)*size z) := by gcongr; linarith
  exact (add_le_add h1 h2).trans (by rw [← two_mul]; gcongr;linarith [Real.add_one_le_exp (size z)])

theorem Grows.neg (h : Grows F) : Grows (fun i z => -F i z) := by
  simpa only [neg_one_mul] using (Grows.const (-1)).mul h

theorem Grows.sub (h : Grows F) (k : Grows G) : Grows (fun i z => F i z - G i z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Grows.sq (h : Grows F) : Grows (fun i z => F i z ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem Grows.div_const (h : Grows F) (c : ℝ) : Grows (fun i z => F i z / c) := by
  simpa only [div_eq_mul_inv] using h.mul (Grows.const c⁻¹)

theorem Grows.comp (h : Grows F) (g : κ → ι) : Grows (fun i => F (g i)) :=
  let ⟨c,hc,h⟩ := h
  ⟨c,hc,fun i => h (g i)⟩

theorem Grows.dom (h : Grows F) (L : ℝ) :
    ∃ g : Point → ℝ, Integrable g (layerLaw L) ∧ ∀ i z, ‖F i z‖ ≤ g z :=
  let ⟨c,_,h⟩ := h
  ⟨_,size_int L c,h⟩

theorem Grows.int (h : Grows F) (L : ℝ) (i : ι) (hm : Measurable (F i)) :
    Integrable (F i) (layerLaw L) := by
  obtain ⟨g,hg,h⟩ := h.dom L
  exact hg.mono' hm.aestronglyMeasurable (ae_of_all _ (h i))

theorem size_move (L d e : ℝ) (x : U) (z : Point) :
    size (move L d e x z) ≤ (1+|d*L|+|e*L|)*size z := by
  have hh (c : ℝ) (f : Profile) : ‖slide c x f‖ ≤ ‖f‖ + |c| := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (tent_norm x)
  have hv : size (move L d e x z) ≤ size z + (|d*L|+|e*L|) := by
    change 1 + ‖slide (d*L) x z.1‖ + ‖slide (e*L) x z.2‖ ≤ _
    unfold size
    linarith [hh (d*L) z.1,hh (e*L) z.2]
  exact hv.trans (by nlinarith [mul_le_mul_of_nonneg_left (size_one z) (add_nonneg (abs_nonneg (d*L)) (abs_nonneg (e*L)))])

theorem Grows.move (h : Grows F) (L d e : ℝ) (x : ι → U) :
    Grows (fun i z => F i (Station.move L d e (x i) z)) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a*(1+|d*L|+|e*L|),by positivity,fun i z => (h _ _).trans ?_⟩
  rw [mul_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (size_move ..) ha)

theorem charge_grows (d e : ℝ) (x : ι → U) : Grows (fun i => charge d e (x i)) := by
  refine ⟨|d|+|e|,by positivity,fun i z => ?_⟩
  dsimp only
  rw [charge,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,add_mul]
  have h1 := (z.1.norm_coe_le_norm (x i)).trans (show ‖z.1‖ ≤ size z by unfold size;linarith [norm_nonneg z.2])
  have h2 := (z.2.norm_coe_le_norm (x i)).trans (show ‖z.2‖ ≤ size z by unfold size;linarith [norm_nonneg z.1])
  refine add_le_add ((le_abs_self _).trans ?_) ((le_abs_self _).trans ?_) <;> rw [abs_mul]
  · exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

def rho (L u v : ℝ) (z : Point) := layerWeight L u v z / brownianZ L u v

theorem rho_cont (hL : 0 < L) (u v : ℝ) : Continuous (rho L u v) := by
  have ha := (Geometry.continuous_pathArea L).comp (continuous_fst.sub continuous_snd).neg
  have hg : Continuous gap := continuous_fst.sub continuous_snd
  exact ((ha.rpow_const (fun _ => Or.inl (area_pos hL _).ne')).mul
    (continuous_const.mul (hg.eval continuous_const)).rexp).div_const _

theorem rho_grows (hL : 0 < L) (u v : ℝ) : Grows (fun (_ : ι) => rho L u v) := by
  apply Grows.div_const (F := fun (_ : ι) => layerWeight L u v)
  refine ⟨(|Real.log L|+1)*|-(u+v)| + |-v|,by positivity,fun i z => ?_⟩
  have hz : ‖gap z‖ ≤ size z := (norm_sub_le _ _).trans (by unfold size;linarith)
  have hm : |Real.log (pathArea L (-gap z))| ≤ (|Real.log L|+1)*size z := by
    refine (abs_log_area_le hL _).trans ?_
    rw [norm_neg]
    nlinarith [mul_le_mul_of_nonneg_left (size_one z) (abs_nonneg (Real.log L))]
  rw [abs_of_pos (layerWeight_pos hL ..),layerWeight,Real.rpow_def_of_pos (area_pos hL _),
    ← Real.exp_add,Real.exp_le_exp,add_mul,mul_right_comm (|Real.log L|+1)]
  refine add_le_add ((le_abs_self _).trans ?_) ((le_abs_self _).trans ?_) <;> rw [abs_mul]
  · exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (((gap z).norm_coe_le_norm 1).trans hz) (abs_nonneg _)

theorem tilt_integral (hL : 0 < L) (u v : ℝ) (F : Point → ℝ) :
    (∫ z, F z ∂tiltedLayerLaw L u v) = ∫ z, rho L u v z * F z ∂layerLaw L := by
  rw [tiltedLayerLaw,integral_withDensity_eq_integral_toReal_smul₀
    ((integrable_layerWeight hL u v).div_const _).aemeasurable.ennreal_ofReal (by simp)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (layerWeight_pos hL u v z).le (brownianZ_pos hL u v).le)]
    rfl)

theorem tilt_moment (hL : 0 < L) (u v : ℝ) : Moment (tiltedLayerLaw L u v) := by
  have he : Grows (fun (_ : Unit) (z : Point) => Real.exp (4*‖z.1‖)) :=
    ⟨4,by norm_num,fun _ z => by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
      unfold size
      linarith [norm_nonneg z.2]⟩
  have hi := ((rho_grows hL u v).mul he).int L () ((rho_cont hL u v).measurable.mul (by fun_prop))
  rw [Moment,tiltedLayerLaw,integrable_withDensity_iff_integrable_smul₀'
    ((integrable_layerWeight hL u v).div_const _).aemeasurable.ennreal_ofReal (by simp)]
  apply hi.congr
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (div_nonneg (layerWeight_pos hL u v z).le (brownianZ_pos hL u v).le)]
  rfl

end Station
end KPZJT.Robin
