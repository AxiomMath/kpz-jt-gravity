import KPZJT.Proofs.SpectralBarnesReflection
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Liouville
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Real
namespace KPZJT

def reflectedKernel (b : Bool) (p : ℂ × ℂ × ℂ) :=
  barnesReflectedTransition p.1 p.2.1 p.2.2 b

def reflectedDiff (δ w z : ℂ) (b : Bool) :=
  fderiv ℂ (reflectedKernel b) (δ,w,z) (1,0,0)

def barnesReflectedPart (δ w z : ℂ) (b : Bool) :=
  if Complex.sin ((π:ℂ)*δ) = 0 then
    reflectedDiff δ w z b / (Complex.cos ((π:ℂ)*δ) * (π:ℂ))
  else barnesReflectedTransition δ w z b / Complex.sin ((π:ℂ)*δ)

theorem gamma_analytic_regular {z : ℂ} (h : z ∉ nonpositiveIntegers) :
    AnalyticAt ℂ Complex.Gamma z := by
  have hi := (Complex.differentiable_one_div_Gamma.analyticAt z).inv
    (inv_ne_zero (Complex.Gamma_ne_zero (fun n hn => h ⟨n,hn.symm⟩)))
  simpa only [Pi.inv_def,inv_inv] using hi

theorem gamma_regular_open : IsOpen nonpositiveIntegersᶜ := by
  have h : nonpositiveIntegersᶜ = {z | (Complex.Gamma z)⁻¹ ≠ 0} := by
    ext z
    simp only [mem_compl_iff,nonpositiveIntegers,mem_range,mem_setOf_eq,ne_eq,
      inv_eq_zero,Complex.Gamma_eq_zero_iff]
    simp only [eq_comm]
  rw [h]
  exact isOpen_ne_fun Complex.differentiable_one_div_Gamma.continuous continuous_const

def reflectedArg (a b : Bool) (p : ℂ × ℂ × ℂ) := barnesSignedTransition p.1 p.2.1 p.2.2 a b

theorem reflectedArg_analytic (a b : Bool) (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (reflectedArg a b) p := by
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) p := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2) p := analyticAt_snd
  have hw : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) p := analyticAt_fst.comp h2
  have hz : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) p := analyticAt_snd.comp h2
  have h3 := (analyticAt_const (v := barnesSign a)).mul hw
  have h4 := (analyticAt_const (v := barnesSign b)).mul hz
  exact ((h1.neg.add h3).add h4).div_const (c:=2)

theorem reflectedRecip_analytic (a b : Bool) (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun p => reciprocalGamma (1-reflectedArg a b p)) p := by
  have h : AnalyticAt ℂ (fun p => 1-reflectedArg a b p) p :=
    (analyticAt_const (v := (1:ℂ))).sub (reflectedArg_analytic a b p)
  exact (Complex.differentiable_one_div_Gamma.analyticAt _).comp h

theorem reflectedKernel_analytic (δ w z : ℂ) (b : Bool)
    (hG : ∀ a, barnesSignedTransition δ w z a (!b) ∉ nonpositiveIntegers) :
    AnalyticAt ℂ (reflectedKernel b) (δ,w,z) := by
  let p := (δ,w,z)
  have hg (a : Bool) : AnalyticAt ℂ (fun p => Complex.Gamma (reflectedArg a (!b) p)) p := by
    have ht : AnalyticAt ℂ Complex.Gamma (reflectedArg a (!b) p) := gamma_analytic_regular (hG a)
    exact ht.comp (reflectedArg_analytic a (!b) p)
  have h1 := (reflectedRecip_analytic true b p).fun_mul (reflectedRecip_analytic false b p)
  have h2 := (hg true).fun_mul (hg false)
  have h3 := ((analyticAt_const (v := (π:ℂ)^2)).fun_mul h1).fun_mul h2
  unfold reflectedKernel
  simpa only [barnesReflectedTransition,barnesHalfTransition,Fintype.prod_bool,
    reflectedArg,p] using h3

theorem reflectedDiff_hasDerivAt (δ w z : ℂ) (b : Bool)
    (hG : ∀ a, barnesSignedTransition δ w z a (!b) ∉ nonpositiveIntegers) :
    HasDerivAt (fun x => barnesReflectedTransition x w z b) (reflectedDiff δ w z b) δ := by
  have hi : HasDerivAt (fun x => (x,w,z)) (1,0,0) δ :=
    (hasDerivAt_id' δ).prodMk (hasDerivAt_const δ (w,z))
  exact (reflectedKernel_analytic δ w z b hG).differentiableAt.hasFDerivAt.comp_hasDerivAt δ hi

theorem analyticAt_barnesReflectedPart (δ w z : ℂ) (b : Bool)
    (hG : ∀ a, barnesSignedTransition δ w z a (!b) ∉ nonpositiveIntegers) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => barnesReflectedPart δ p.1 p.2 b) (w,z) := by
  have ha := reflectedKernel_analytic δ w z b hG
  have hi : AnalyticAt ℂ (fun p : ℂ × ℂ => (δ,p)) (w,z) := analyticAt_const.prod analyticAt_id
  by_cases hδ : Complex.sin ((π:ℂ)*δ) = 0
  · simp only [barnesReflectedPart,hδ,ite_true]
    have hL := (ContinuousLinearMap.apply ℂ ℂ ((1,0,0) : ℂ × ℂ × ℂ)).analyticAt
      (fderiv ℂ (reflectedKernel b) (δ,w,z))
    exact ((hL.comp ha.fderiv).comp (f := fun p : ℂ × ℂ => (δ,p)) hi).div_const
  simp only [barnesReflectedPart,hδ,ite_false]
  exact (ha.comp (f := fun p : ℂ × ℂ => (δ,p)) hi).div_const

end KPZJT
