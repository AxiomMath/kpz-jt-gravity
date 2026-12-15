import KPZJT.Claims.Geometry
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section

open MeasureTheory Set

namespace KPZJT.Geometry

/- The estimates and change of variables here use the proof of the Basset–Macdonald
   representation in PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind. -/

private theorem exp_abs_le_two_cosh (x : ℝ) : Real.exp |x| ≤ 2*Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-x)]
  · rw [abs_of_neg hx]
    linarith [Real.exp_pos x]

private theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ioi 0) :=
    hpos.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iic 0) := by
    have hIci : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ici 0) :=
      hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def] using hIci
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private theorem integrable_realBesselK_exp (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => Real.exp (-x*Real.cosh t+ν*t)) := by
  let a := |ν|+1
  have ha : 0 < a := by dsimp only [a]; positivity
  let M := Real.log (2*a/x)
  have hM : (x/2)*Real.exp M = a := by
    dsimp only [M]
    rw [Real.exp_log (by positivity)]
    field_simp
  refine (integrable_exp_neg_abs.const_mul (Real.exp (a*(M-1)))).mono' (by fun_prop) ?_
  exact Filter.Eventually.of_forall fun t => by
    change ‖Real.exp (-x*Real.cosh t+ν*t)‖ ≤ Real.exp (a*(M-1))*Real.exp (-|t|)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := Real.add_one_le_exp (|t|-M)
    rw [Real.exp_sub,add_comm] at hm
    have hm' := mul_le_mul_of_nonneg_left hm ha.le
    have hS : a*(1+(|t|-M)) ≤ x*Real.cosh t := calc
      _ ≤ a*(Real.exp |t|/Real.exp M) := hm'
      _ = (x/2)*Real.exp |t| := by rw [← hM]; field_simp [(Real.exp_pos M).ne']
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (exp_abs_le_two_cosh t) (div_nonneg hx.le two_pos.le)]
    have hb : ν*t ≤ |ν| * |t| := (le_abs_self (ν*t)).trans_eq (abs_mul _ _)
    dsimp only [a] at hS ⊢
    nlinarith

theorem integrable_realBesselK_integrand (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν*t)) := by
  have h (t : ℝ) : Real.exp (-x * Real.cosh t) * Real.cosh (ν*t) =
      (Real.exp (-x*Real.cosh t+ν*t)+Real.exp (-x*Real.cosh t+(-ν)*t))/2 := by
    rw [Real.cosh_eq (ν*t),Real.exp_add,Real.exp_add,neg_mul]
    ring
  exact (((integrable_realBesselK_exp ν hx).add (integrable_realBesselK_exp (-ν) hx)).div_const 2).congr
    (ae_of_all _ fun t => (h t).symm)

theorem realBesselK_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < realBesselK ν x := by
  rw [realBesselK,setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν*t)) = univ :=
      eq_univ_iff_forall.mpr (fun t => (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne')
    rw [hsupp,univ_inter]
    simp
  · exact ae_of_all _ fun _ => (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le
  · exact (integrable_realBesselK_integrand ν hx).integrableOn

theorem realBesselK_eq_basset_integral (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    realBesselK ν x =
      (1/2)*∫ u in Ioi (0 : ℝ), u^(ν-1)*Real.exp (-(x/2)*(u+u⁻¹)) := by
  have hf := integrable_realBesselK_exp ν hx
  have hfn := integrable_realBesselK_exp (-ν) hx
  let f := fun t : ℝ => Real.exp (-x*Real.cosh t+ν*t)
  let fn := fun t : ℝ => Real.exp (-x*Real.cosh t+(-ν)*t)
  let F := fun t : ℝ => Real.exp (-x*Real.cosh t)*Real.cosh (ν*t)
  have hneg : (∫ t, fn t) = ∫ t, f t := by
    rw [← integral_neg_eq_self f]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by dsimp only [f,fn]; rw [Real.cosh_neg,neg_mul,mul_neg,neg_mul]
  have hadd : (∫ t, f t)+(∫ t, fn t) = 2*∫ t, F t := by
    have hf' : Integrable f := hf
    have hfn' : Integrable fn := hfn
    rw [← integral_add hf' hfn', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [f,fn,F]
    rw [Real.exp_add,Real.exp_add,Real.cosh_eq (ν*t),neg_mul]
    ring
  have hEven : (∫ t, F t) = 2*realBesselK ν x := by
    have hAbs := integral_comp_abs (f := F)
    have he : (fun t => F |t|) = F := by
      funext t
      rcases le_or_gt 0 t with ht|ht
      · rw [abs_of_nonneg ht]
      · dsimp only [F]; rw [abs_of_neg ht,Real.cosh_neg,mul_neg,Real.cosh_neg]
    rw [he] at hAbs
    exact hAbs
  have hVal : (∫t, f t) = 2*realBesselK ν x := by
    rw [hneg,hEven] at hadd
    linarith
  have hImg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by rw [image_univ,Real.range_exp]
  rw [← hImg,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn,setIntegral_univ]
  have hTrans (t : ℝ) : |Real.exp t| •
        ((Real.exp t)^(ν-1)*Real.exp (-(x/2)*(Real.exp t+(Real.exp t)⁻¹))) = f t := by
    rw [smul_eq_mul,abs_of_pos (Real.exp_pos _),← Real.exp_mul,← mul_assoc,← Real.exp_add,
      ← Real.exp_neg,
      show -(x/2)*(Real.exp t+Real.exp (-t)) = -x*Real.cosh t by rw [Real.cosh_eq]; ring,
      ← Real.exp_add]
    dsimp only [f]
    congr 1
    ring
  simp only [hTrans]
  rw [hVal]
  ring

end KPZJT.Geometry
