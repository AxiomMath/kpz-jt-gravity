import KPZJT.Proofs.NoiseLinear
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open Complex (I)

variable {X Y G : RV} {T c : ℝ} {s t : U}

def phase (x : ℝ) := Complex.exp (I * x)

@[fun_prop] theorem phase_cont : Continuous phase := by unfold phase; fun_prop
@[fun_prop] theorem phase_meas : Measurable phase := phase_cont.measurable

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]

def test (T : ℝ) (X Y : RV) : ℂ := ∫ ω, phase (X ω) * Y ω ∂noiseLaw T

def mass (T : ℝ) (X : RV) := ∫ ω, phase (X ω) ∂noiseLaw T

theorem mass_ne (T : ℝ) (h : LinearNoise X) : mass T X ≠ 0 := by
  have hg := h.gaussian T
  have hl : HasLaw X (gaussianReal (∫ ω, X ω ∂noiseLaw T) (Var[X;noiseLaw T]).toNNReal)
      (noiseLaw T) := ⟨hg.aemeasurable,hg.map_eq_gaussianReal⟩
  change complexMGF X (noiseLaw T) I ≠ 0
  rw [complexMGF_gaussianReal hl]
  exact Complex.exp_ne_zero _

theorem gaussian_phase {v : ℝ≥0} (hg : HasLaw G (gaussianReal 0 v) (noiseLaw T)) (c : ℝ) :
    ∫ ω, phase (c*G ω) * G ω ∂noiseLaw T =
      (I * ((v:ℝ)*c : ℝ)) * ∫ ω, phase (c*G ω) ∂noiseLaw T := by
  let z := I*c
  have hu : integrableExpSet G (noiseLaw T) = univ :=
    eq_univ_of_forall fun t => hg.integrable_comp (integrable_exp_mul_gaussianReal t)
  have hd := hasDerivAt_complexMGF (μ := noiseLaw T) (X := G) (z := z) (by simp [hu])
  have hf : complexMGF G (noiseLaw T) = fun w : ℂ => Complex.exp ((v:ℂ)*w^2/2) := by
    funext w
    simp [complexMGF_gaussianReal hg]
  have h := ((((hasDerivAt_id' z).pow 2).const_mul (v:ℂ)).div_const 2).cexp
  rw [hf] at hd
  have he : (∫ ω, phase (c*G ω) ∂noiseLaw T) = complexMGF G (noiseLaw T) z := by
    simp only [phase,z,complexMGF,Complex.ofReal_mul,mul_assoc]
  rw [he,hf]
  have hh := hd.unique h
  simp only [phase,Complex.ofReal_mul,← mul_assoc,z]
  rw [show (∫ ω, Complex.exp (I * c * G ω) * G ω ∂noiseLaw T) =
      ∫ ω, (G ω:ℂ) * Complex.exp (z*G ω) ∂noiseLaw T from
    integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _),hh]
  unfold z
  simp only [Pi.pow_apply]
  ring

theorem test_split (hx : LinearNoise X) (hy : Past T s Y) {k : ℕ} (hst : s ≤ t)
    (hc : cov[X,inc k s t;noiseLaw T] = 0) (c : ℝ)
    (F : ℝ → ℝ) (hf : Measurable F) :
    test T (X+c • inc k s t) (Y * (F ∘ inc k s t)) =
      test T X Y * ∫ ω, phase (c*inc k s t ω) * F (inc k s t ω) ∂noiseLaw T := by
  let A (p : ℝ × ℝ) := phase p.1 * p.2
  let B (x : ℝ) := phase (c*x) * F x
  have ha : Measurable A := by unfold A;fun_prop
  have hb : Measurable B := by unfold B;fun_prop
  have h := (hx.indep hy k hst hc).comp ha hb
  have hi := h.integral_fun_mul_eq_mul_integral
    (ha.comp_aemeasurable (hx.meas.aemeasurable.prodMk
      (AEStronglyMeasurable.mono (past_full _) hy).aemeasurable)).aestronglyMeasurable
    ((hb.comp (inc_meas ..)).aestronglyMeasurable)
  refine (integral_congr_ae ?_).trans hi
  filter_upwards with ω
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Function.comp_apply,
    Complex.ofReal_mul,phase_add,A,B]
  ring

theorem test_inc (hT : 0 < T) (hx : LinearNoise X) (hy : Past T s Y) (k : ℕ) (hst : s < t) :
    test T X (Y * inc k s t) = I * (cov[X,inc k s t;noiseLaw T] : ℝ) * test T X Y := by
  let G := inc k s t
  let v := variance T s t
  have hv : (v:ℝ) = T*((t:ℝ)-s) := Real.coe_toNNReal _ (mul_nonneg hT.le
    (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst.le)))
  have hp : 0 < (v:ℝ) := hv.symm ▸ mul_pos hT (sub_pos.mpr (Subtype.coe_lt_coe.mpr hst))
  let c := cov[X,G;noiseLaw T] / (v:ℝ)
  let Q := X-c • G
  have hq : LinearNoise Q := hx.sub ((LinearNoise.step k s t).smul c)
  have hc : (v:ℝ)*c = cov[X,G;noiseLaw T] := mul_div_cancel₀ _ hp.ne'
  have hg : cov[G,G;noiseLaw T] = (v:ℝ) := by
    simp only [G,covariance,inc_zero hT.le _ hst.le,sub_zero,inc_cov hT.le k k hst.le hst.le,
      min_self,ite_true,hv]
  have ho : cov[Q,inc k s t;noiseLaw T] = 0 := by
    have hm : MemLp G 2 (noiseLaw T) := inc_mem ..
    change cov[X-c • G,G;noiseLaw T] = _
    rw [covariance_sub_left (hx.mem _) (hm.const_smul _) hm,covariance_smul_left,hg,mul_comm c,hc,sub_self]
  have h1 := test_split hq hy hst.le ho c id measurable_id
  have h2 := test_split hq hy hst.le ho c (fun _ => 1) measurable_const
  have he : Q+c • inc k s t = X := sub_add_cancel _ _
  rw [he,Function.id_comp] at h1
  rw [he,show (fun _ : ℝ => (1:ℝ)) ∘ inc k s t = 1 from rfl,mul_one] at h2
  simp only [id_eq,gaussian_phase (inc_law hT.le k hst.le) c] at h1
  simp only [Complex.ofReal_one,mul_one] at h2
  rw [h1,h2,show ((variance T s t:ℝ)*c)=cov[X,inc k s t;noiseLaw T] from hc]
  ring

end KPZJT.Robin
