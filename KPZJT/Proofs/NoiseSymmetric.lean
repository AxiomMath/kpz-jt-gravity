import KPZJT.Proofs.NoiseMoment
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

variable {Λ : Type*} [MeasurableSpace Λ] {P : Measure Λ} {X Y G : Λ → ℝ}

theorem mem16 (hx : MemLp X 32 P) : MemLp (fun ω => X ω ^ 2) 16 P := by
  have h : MemLp (fun ω => X ω ^ 2) (↑(16:ℕ)) P := by
    rw [mem_pow_iff (by decide : (16:ℕ) ≠ 0) (by exact hx.aestronglyMeasurable.pow 2)]
    simp only [norm_pow,← pow_mul]
    exact MemLp.integrable_norm_pow (p := 2*16) (by norm_num; exact hx) (by decide)
  simpa using h

theorem norm32 (hx : MemLp X 32 P) : lpNorm X 32 P ^ 32 = ∫ ω, X ω ^ 32 ∂P := by
  simpa using lp_even (by decide : (32:ℕ) ≠ 0) (by decide) hx.aestronglyMeasurable

theorem norm16 (hx : MemLp X 16 P) : lpNorm X 16 P ^ 16 = ∫ ω, X ω ^ 16 ∂P := by
  simpa using lp_even (by decide : (16:ℕ) ≠ 0) (by decide) hx.aestronglyMeasurable

theorem norm16_sq (hx : MemLp X 32 P) :
    lpNorm (fun ω => X ω ^ 2) 16 P = lpNorm X 32 P ^ 2 := by
  apply (pow_left_inj₀ lpNorm_nonneg (sq_nonneg _) (by decide : (16:ℕ) ≠ 0)).mp
  rw [norm16 (mem16 hx),← pow_mul,show 2*16=32 by decide,norm32 hx]
  simp_rw [← pow_mul]

theorem int32 (hx : MemLp X 32 P) : Integrable (fun ω => X ω ^ 32) P :=
  even_int (by decide : 32 ≠ 0) (by decide) (by simpa using hx)

theorem int16 (hx : MemLp X 16 P) : Integrable (fun ω => X ω ^ 16) P :=
  even_int (by decide : 16 ≠ 0) (by decide) (by simpa using hx)

theorem symm_bound (hx : MemLp X 32 P) (hy : MemLp Y 32 P)
    (hs : IdentDistrib (X+Y) (X-Y) P P) :
    lpNorm (X+Y) 32 P ^ 2 ≤ lpNorm X 32 P ^ 2 + 31 * lpNorm Y 32 P ^ 2 := by
  let Z := (fun ω => X ω ^ 2) + (31:ℝ) • (fun ω => Y ω ^ 2)
  have hz : MemLp Z 16 P := (mem16 hx).add ((mem16 hy).const_smul _)
  have h1 : lpNorm Z 16 P ≤ lpNorm X 32 P ^ 2 + 31 * lpNorm Y 32 P ^ 2 := by
    refine (lpNorm_add_le (mem16 hx) (g := (31:ℝ) • (fun ω => Y ω ^ 2))
      (by norm_num)).trans_eq ?_
    rw [lpNorm_const_smul,norm16_sq hx,norm16_sq hy]
    norm_num
  refine le_trans ((pow_le_pow_iff_left₀ (sq_nonneg _) lpNorm_nonneg
    (by decide : (16:ℕ) ≠ 0)).mp ?_) h1
  rw [← pow_mul,show 2*16=32 by decide,norm32 (hx.add hy),norm16 hz]
  have he := (hs.comp (by fun_prop : Measurable (fun x : ℝ => x^32))).integral_eq
  simp only [Function.comp_def] at he
  have h := integral_mono (f := fun ω => (X+Y) ω ^ 32 + (X-Y) ω ^ 32)
    ((int32 (hx.add hy)).add (int32 (hx.sub hy))) ((int16 hz).const_mul 2)
      (fun ω => sym32 (X ω) (Y ω))
  rw [integral_add (int32 (hx.add hy)) (int32 (hx.sub hy)),integral_const_mul,← he] at h
  linarith

theorem symm_two (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hs : IdentDistrib (X+Y) (X-Y) P P) :
    lpNorm (X+Y) 2 P ^ 2 = lpNorm X 2 P ^ 2 + lpNorm Y 2 P ^ 2 := by
  have he := (hs.comp (by fun_prop : Measurable (fun x : ℝ => x^2))).integral_eq
  simp only [Function.comp_def] at he
  have h : (∫ ω, (X+Y) ω ^ 2 + (X-Y) ω ^ 2 ∂P) = ∫ ω, 2 * (X ω ^ 2 + Y ω ^ 2) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [integral_add (hx.add hy).integrable_sq (hx.sub hy).integrable_sq,← he, integral_const_mul,
    integral_add hx.integrable_sq hy.integrable_sq] at h
  rw [lp_sq (hx.add hy).aestronglyMeasurable, lp_sq hx.aestronglyMeasurable,
    lp_sq hy.aestronglyMeasurable]
  linarith

theorem symm_law [IsProbabilityMeasure P] {v : ℝ≥0}
    (hx : AEMeasurable X P) (hy : AEMeasurable Y P) (hg : HasLaw G (gaussianReal 0 v) P)
    (hind : IndepFun (fun ω => (X ω,Y ω)) G P) (c : ℝ) :
    IdentDistrib (X + c • (Y * G)) (X - c • (Y * G)) P P := by
  let Z (ω : Λ) := (X ω,Y ω)
  have hZ : AEMeasurable Z P := hx.prodMk hy
  have hg' : HasLaw (-G) (gaussianReal 0 v) P := by simpa using gaussianReal_neg hg
  have hi : IndepFun Z (-G) P := hind.comp measurable_id measurable_neg
  have h : IdentDistrib (fun ω => (Z ω,G ω)) (fun ω => (Z ω,-G ω)) P P := by
    refine ⟨hZ.prodMk hg.aemeasurable,hZ.prodMk hg'.aemeasurable,?_⟩
    change P.map (fun ω => (Z ω,G ω)) = P.map (fun ω => (Z ω,(-G) ω))
    rw [hind.map_prod_eq_prod_map_map hZ hg.aemeasurable,
      hi.map_prod_eq_prod_map_map hZ hg'.aemeasurable,hg.map_eq,hg'.map_eq]
  have hh := h.comp (by fun_prop : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1 + c*(p.1.2*p.2)))
  simpa only [Function.comp_def,Z,Pi.add_def,Pi.sub_def,Pi.smul_def,Pi.mul_def,smul_eq_mul,
    mul_neg,sub_eq_add_neg,Pi.neg_apply] using hh

end KPZJT.Robin
