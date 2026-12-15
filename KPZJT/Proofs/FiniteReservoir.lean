import KPZJT.Proofs.FiniteAttraction
import KPZJT.Proofs.FiniteLiggett

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace KPZJT

noncomputable def reservoirDensity (C : ℝ) : ℝ := (1+C)⁻¹

def coinWeight (ρ : ℝ) (b : Bool) : ℝ := if b then ρ else 1-ρ

noncomputable def reservoirMass {N : ℕ} (ρ : ℝ) (τ : Configuration N) : ℝ :=
  ∏ i, coinWeight ρ (τ i)

private theorem coinWeight_sum (ρ : ℝ) : ∑ b : Bool, coinWeight ρ b = 1 := by
  rw [Fintype.sum_bool]
  simp [coinWeight]

theorem reservoirMass_sum {N : ℕ} (ρ : ℝ) : ∑ τ : Configuration N, reservoirMass ρ τ = 1 := by
  have h := Finset.sum_prod_piFinset (ι := Fin N) (Finset.univ : Finset Bool) (fun _ => coinWeight ρ)
  simpa only [reservoirMass,Fintype.piFinset_univ,coinWeight_sum,Finset.prod_const_one] using h

theorem reservoirMass_nonneg {N : ℕ} {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (τ : Configuration N) :
    0 ≤ reservoirMass ρ τ := by
  unfold reservoirMass coinWeight
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

theorem rootRates_reservoir_mass {N : ℕ} (hN : 0 < N) {q A B C D : ℝ}
    (h : physicalRoots q ⟨A,B,C,D⟩) (hAC : A*C = 1) :
    asepMass (N := N) q (rootRates q ⟨A,B,C,D⟩) = reservoirMass (reservoirDensity C) := by
  let ρ := reservoirDensity C
  have hC₀ : 0 ≤ C := h.2.2.2.1
  have hA₀ : 0 ≤ A := h.2.2.1
  have hB₀ : 0 < 1+B := by linarith [h.2.2.2.2.1]
  have hD₀ : 0 < 1+D := by linarith [h.2.2.2.2.2.2.1]
  have hρ₀ : 0 ≤ ρ := inv_nonneg.mpr (by positivity)
  have hρ₁ : ρ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hρ : 1-ρ = C*ρ := by dsimp [ρ,reservoirDensity]; field_simp; ring
  have hρ' : ρ = A*(1-ρ) := by rw [hρ,← mul_assoc,hAC,one_mul]
  let R := rootRates q ⟨A,B,C,D⟩
  let j := (1-q)*ρ*(1-ρ)
  have hLeft : R.α*(1-ρ)-R.γ*ρ = j := by
    change ((1-q)/((1+C)*(1+D)))*(1-ρ) - (-C*D*((1-q)/((1+C)*(1+D))))*ρ = _
    unfold j
    rw [hρ]
    dsimp [ρ,reservoirDensity]
    field_simp
    ring
  have hρA : 1-ρ = (1+A)⁻¹ := by
    have he : (1+A)*(1-ρ) = 1 := by linarith only [hρ']
    rw [← one_div,eq_div_iff (by positivity)]
    simpa only [mul_comm (1-ρ) (1+A)] using he
  have hρA' : ρ = A*(1+A)⁻¹ := hρ'.trans (congrArg (A * ·) hρA)
  have hRight : R.β*ρ-R.δ*(1-ρ) = j := by
    change ((1-q)/((1+A)*(1+B)))*ρ - (-A*B*((1-q)/((1+A)*(1+B))))*(1-ρ) = _
    unfold j
    rw [hρA,hρA']
    field_simp
    ring
  let w (l : List Bool) : ℂ := (l.map (fun b => (coinWeight ρ b : ℂ))).prod
  have hw (τ : Configuration N) : w (List.ofFn τ) = (reservoirMass ρ τ:ℂ) := by
    simp [w,reservoirMass,List.prod_ofFn,Complex.ofReal_prod]
  apply Eq.symm
  refine asepMass_unique (rootRates_physical h) _ ⟨reservoirMass_nonneg hρ₀ hρ₁,reservoirMass_sum ρ,fun η => ?_⟩
  change ∑ τ : Configuration N, (reservoirMass ρ τ:ℂ)*asepGenerator q (complexRates R) τ η = 0
  simp_rw [← hw]
  apply sum_dehp_weight_generator hN _ _ (j:ℂ) w
  · intro l r
    simp only [w,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,coinWeight,
      Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_sub,Complex.ofReal_one,j,Complex.ofReal_mul]
    ring
  · intro r
    have hL := congrArg Complex.ofReal hLeft
    push_cast at hL
    simp only [w,List.map_cons,List.prod_cons,complexRates,coinWeight,Bool.false_eq_true,ite_false,ite_true,
      Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination (norm := ring) ((List.map (fun b : Bool => ((if b then ρ else 1-ρ : ℝ):ℂ)) r).prod) * hL
  · intro l
    have hR := congrArg Complex.ofReal hRight
    push_cast at hR
    simp only [w,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      complexRates,coinWeight,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination (norm := ring) ((List.map (fun b : Bool => ((if b then ρ else 1-ρ : ℝ):ℂ)) l).prod) * hR

private theorem rootRates_mono {q A₁ A₂ B C₁ C₂ D : ℝ}
    (h₁ : physicalRoots q ⟨A₁,B,C₁,D⟩) (h₂ : physicalRoots q ⟨A₂,B,C₂,D⟩)
    (hA : A₁ ≤ A₂) (hC : C₂ ≤ C₁) :
    (rootRates q ⟨A₁,B,C₁,D⟩).AttractiveLE (rootRates q ⟨A₂,B,C₂,D⟩) := by
  have hA₁ : 0 ≤ A₁ := h₁.2.2.1
  have hA₂ : 0 ≤ A₂ := h₂.2.2.1
  have hC₁ : 0 ≤ C₁ := h₁.2.2.2.1
  have hC₂ : 0 ≤ C₂ := h₂.2.2.2.1
  have hq : 0 ≤ 1-q := sub_nonneg.mpr h₁.2.1.le
  have hB : 0 < 1+B := by linarith [h₁.2.2.2.2.1]
  have hB' : B ≤ 0 := h₁.2.2.2.2.2.1
  have hD : 0 < 1+D := by linarith [h₁.2.2.2.2.2.2.1]
  have hD' : D ≤ 0 := h₁.2.2.2.2.2.2.2
  have hr {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) : x/(1+x) ≤ y/(1+y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hxy]
  refine ⟨?_,?_,?_,?_⟩
  · change (1-q)/((1+C₁)*(1+D)) ≤ (1-q)/((1+C₂)*(1+D))
    exact div_le_div_of_nonneg_left hq (by positivity) (by gcongr)
  · change (1-q)/((1+A₂)*(1+B)) ≤ (1-q)/((1+A₁)*(1+B))
    exact div_le_div_of_nonneg_left hq (by positivity) (by gcongr)
  · change -C₂*D*((1-q)/((1+C₂)*(1+D))) ≤ -C₁*D*((1-q)/((1+C₁)*(1+D)))
    have he (x : ℝ) : -x*D*((1-q)/((1+x)*(1+D))) = (-D*((1-q)/(1+D)))*(x/(1+x)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (hr hC₂ hC₁ hC) (mul_nonneg (neg_nonneg.mpr hD') (div_nonneg hq hD.le))
  · change -A₁*B*((1-q)/((1+A₁)*(1+B))) ≤ -A₂*B*((1-q)/((1+A₂)*(1+B)))
    have he (x : ℝ) : -x*B*((1-q)/((1+x)*(1+B))) = (-B*((1-q)/(1+B)))*(x/(1+x)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (hr hA₁ hA₂ hA) (mul_nonneg (neg_nonneg.mpr hB') (div_nonneg hq hB.le))

theorem asepExpectation_reservoir_bounds {N : ℕ} (hN : 0 < N) {q : ℝ} {R : BoundaryRoots}
    (h : physicalRoots q R) (hA : 0 < R.A) (hC : 0 < R.C) (hAC : R.A*R.C ≤ 1)
    {f : Configuration N → ℝ} (hf : Monotone f) :
    (∑ τ, reservoirMass (reservoirDensity R.A⁻¹) τ * f τ) ≤ asepExpectation q (rootRates q R) f ∧
    asepExpectation q (rootRates q R) f ≤ ∑ τ, reservoirMass (reservoirDensity R.C) τ * f τ := by
  let low : BoundaryRoots := ⟨R.A,R.B,R.A⁻¹,R.D⟩
  let high : BoundaryRoots := ⟨R.C⁻¹,R.B,R.C,R.D⟩
  have hlo : physicalRoots q low := ⟨h.1,h.2.1,hA.le, by dsimp [low]; positivity,h.2.2.2.2⟩
  have hhi : physicalRoots q high := ⟨h.1,h.2.1,by dsimp [high]; positivity,hC.le,h.2.2.2.2⟩
  have hl₀ : low.A*low.C = 1 := mul_inv_cancel₀ hA.ne'
  have hh₀ : high.A*high.C = 1 := inv_mul_cancel₀ hC.ne'
  have hl : R.C ≤ R.A⁻¹ := by rw [← one_div,le_div_iff₀ hA,mul_comm]; exact hAC
  have hh : R.A ≤ R.C⁻¹ := by rw [← one_div,le_div_iff₀ hC]; exact hAC
  have hL := asepExpectation_mono_rates (rootRates_physical hlo) (rootRates_physical h)
    (rootRates_mono hlo h le_rfl hl) hf
  have hH := asepExpectation_mono_rates (rootRates_physical h) (rootRates_physical hhi)
    (rootRates_mono h hhi hh le_rfl) hf
  unfold asepExpectation at hL hH ⊢
  rw [rootRates_reservoir_mass hN hlo hl₀] at hL
  rw [rootRates_reservoir_mass hN hhi hh₀] at hH
  exact ⟨hL,hH⟩

private theorem reservoirMass_expect_prod {N : ℕ} (ρ : ℝ) (g : Fin N → Bool → ℝ) :
    ∑ τ : Configuration N, reservoirMass ρ τ * ∏ i, g i (τ i) =
      ∏ i, ∑ b, coinWeight ρ b * g i b := by
  simp only [reservoirMass,← Finset.prod_mul_distrib]
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (ι := Fin N) (Finset.univ : Finset Bool) (fun i b => coinWeight ρ b * g i b))

def siteIndicator {N : ℕ} (i : Fin N) (τ : Configuration N) : ℝ := if τ i then 1 else 0

theorem monotone_siteIndicator {N : ℕ} (i : Fin N) : Monotone (siteIndicator i) := by
  intro τ η h
  have hi := h i
  unfold siteIndicator
  cases he : τ i <;> cases he' : η i <;> simp_all
  exact ((by decide : ¬ true ≤ false) hi).elim

theorem monotone_siteIndicator_prod {N : ℕ} (i j : Fin N) :
    Monotone (fun τ => siteIndicator i τ * siteIndicator j τ) := by
  intro τ η h
  exact mul_le_mul ((monotone_siteIndicator i) h) ((monotone_siteIndicator j) h)
    (by unfold siteIndicator; split_ifs <;> norm_num) (by unfold siteIndicator; split_ifs <;> norm_num)

theorem reservoirMass_expect_site {N : ℕ} (ρ : ℝ) (i : Fin N) :
    (∑ τ : Configuration N, reservoirMass ρ τ * siteIndicator i τ) = ρ := by
  let g (j : Fin N) (b : Bool) : ℝ := if j = i then (if b then 1 else 0) else 1
  have h₁ (τ : Configuration N) : (∏ j, g j (τ j)) = siteIndicator i τ := by simp [g,siteIndicator]
  have h₂ (j : Fin N) : (∑ b, coinWeight ρ b * g j b) = if j=i then ρ else 1 := by
    rw [Fintype.sum_bool]
    by_cases h : j=i <;> simp [g,coinWeight,h]
  simpa only [h₁,h₂,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using reservoirMass_expect_prod ρ g

theorem reservoirMass_expect_pair {N : ℕ} (ρ : ℝ) {i j : Fin N} (hij : i ≠ j) :
    (∑ τ : Configuration N, reservoirMass ρ τ * (siteIndicator i τ * siteIndicator j τ)) = ρ^2 := by
  let g (k : Fin N) (b : Bool) : ℝ := (if k=i then (if b then 1 else 0) else 1)*
    (if k=j then (if b then 1 else 0) else 1)
  have h₁ (τ : Configuration N) : (∏ k, g k (τ k)) = siteIndicator i τ * siteIndicator j τ := by
    simp only [g,siteIndicator,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  have h₂ (k : Fin N) : (∑ b, coinWeight ρ b * g k b) = (if k=i then ρ else 1)*(if k=j then ρ else 1) := by
    rw [Fintype.sum_bool]
    by_cases hi : k=i <;> by_cases hj : k=j
    · exact (hij (hi.symm.trans hj)).elim
    all_goals simp [g,coinWeight,hi,hj,hij,hij.symm]
  have h := reservoirMass_expect_prod ρ g
  simp only [h₁,h₂,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true] at h
  simpa only [pow_two] using h

private theorem scaledRoots_positive_product {L u v r s : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s) :
    let R := scaledRoots L N u v r s
    0 < R.A ∧ 0 < R.C ∧ R.A*R.C < 1 := by
  let q := qN L N
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := (scaledRoots_physical (u := u) (v := v) hL hN hr hs).2.1
  change 0 < q^v ∧ 0 < q^u ∧ q^v*q^u < 1
  refine ⟨Real.rpow_pos_of_pos hq _,Real.rpow_pos_of_pos hq _,?_⟩
  rw [← Real.rpow_add hq,add_comm]
  exact Real.rpow_lt_one hq.le hq' hu

theorem scaledExpectation_reservoir_bounds_any_size {L u v r s : ℝ} {N M : ℕ} (hL : 0 < L) (hN : 0 < N)
    (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s) (hM : 0 < M) {f : Configuration M → ℝ} (hf : Monotone f) :
    (∑ τ, reservoirMass (reservoirDensity ((qN L N)^(-v))) τ * f τ) ≤
      asepExpectation (qN L N) (scaledRates L N u v r s) f ∧
    asepExpectation (qN L N) (scaledRates L N u v r s) f ≤
      ∑ τ, reservoirMass (reservoirDensity ((qN L N)^u)) τ * f τ := by
  obtain ⟨hA,hC,hAC⟩ := scaledRoots_positive_product hL hN hu hr hs
  have h := asepExpectation_reservoir_bounds hM (scaledRoots_physical (u := u) (v := v) hL hN hr hs) hA hC hAC.le hf
  have hq : 0 ≤ qN L N := (Real.exp_pos _).le
  simpa only [scaledRoots,scaledRates,Real.rpow_neg hq] using h

theorem scaledExpectation_reservoir_bounds {L u v r s : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s) {f : Configuration N → ℝ} (hf : Monotone f) :
    (∑ τ, reservoirMass (reservoirDensity ((qN L N)^(-v))) τ * f τ) ≤
      asepExpectation (qN L N) (scaledRates L N u v r s) f ∧
    asepExpectation (qN L N) (scaledRates L N u v r s) f ≤
      ∑ τ, reservoirMass (reservoirDensity ((qN L N)^u)) τ * f τ :=
  scaledExpectation_reservoir_bounds_any_size hL hN hu hr hs hN hf

theorem aux_pair_limit {L u v r s : ℝ} (hL : 0 < L) (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (∑ i : Fin (N+1), (∑ τ : Configuration (N+2),
      asepMass (qN L (N+1)) (scaledRates L (N+1) u v r s) τ *
      (if τ i.castSucc = false ∧ τ i.succ = true then (1:ℝ) else 0))) / ((N:ℝ)+1))
      atTop (𝓝 (1/4)) := by
  let lower (N : ℕ) := reservoirDensity ((qN L (N+1))^(-v))
  let upper (N : ℕ) := reservoirDensity ((qN L (N+1))^u)
  have ht (c : ℝ) : Tendsto (fun N : ℕ => reservoirDensity ((qN L (N+1))^c)) atTop (𝓝 (1/2)) := by
    have hq := (qN_tendsto_one L).comp (tendsto_add_atTop_nat 1)
    have hC := hq.rpow_const (Or.inl (by norm_num : (1:ℝ) ≠ 0) : (1:ℝ) ≠ 0 ∨ 0 ≤ c)
    rw [Real.one_rpow] at hC
    have h1 := (hC.const_add 1).inv₀ (by norm_num)
    simpa only [Function.comp_apply,reservoirDensity,one_div,one_add_one_eq_two] using h1
  have hlow := ((ht (-v)).sub ((ht u).pow 2))
  have hhigh := ((ht u).sub ((ht (-v)).pow 2))
  norm_num at hlow hhigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
  all_goals
    intro N
    have hnum : 0 < (N:ℝ)+1 := by positivity
    have hterm (i : Fin (N+1)) : lower N-(upper N)^2 ≤ (∑ τ : Configuration (N+2),
        asepMass (qN L (N+1)) (scaledRates L (N+1) u v r s) τ *
        (if τ i.castSucc = false ∧ τ i.succ = true then (1:ℝ) else 0)) ∧
       (∑ τ : Configuration (N+2), asepMass (qN L (N+1)) (scaledRates L (N+1) u v r s) τ *
        (if τ i.castSucc = false ∧ τ i.succ = true then (1:ℝ) else 0)) ≤ upper N-(lower N)^2 := by
      have h1 := scaledExpectation_reservoir_bounds_any_size hL (Nat.succ_pos N) hu hr hs (by positivity : 0 < N+2) (monotone_siteIndicator i.succ)
      have h2 := scaledExpectation_reservoir_bounds_any_size hL (Nat.succ_pos N) hu hr hs (by positivity : 0 < N+2)
        (monotone_siteIndicator_prod i.castSucc i.succ)
      simp only [reservoirMass_expect_site] at h1
      change lower N ≤ _ ∧ _ ≤ upper N at h1
      rw [reservoirMass_expect_pair _ i.castSucc_lt_succ.ne,reservoirMass_expect_pair _ i.castSucc_lt_succ.ne] at h2
      change (lower N)^2 ≤ _ ∧ _ ≤ (upper N)^2 at h2
      have he (τ : Configuration (N+2)) : (if τ i.castSucc = false ∧ τ i.succ = true then (1:ℝ) else 0) =
          siteIndicator i.succ τ - siteIndicator i.castSucc τ * siteIndicator i.succ τ := by
        cases h : τ i.castSucc <;> cases h' : τ i.succ <;> simp [siteIndicator,h,h']
      simp only [he,mul_sub,Finset.sum_sub_distrib]
      exact ⟨sub_le_sub h1.1 h2.2,sub_le_sub h1.2 h2.1⟩
  · rw [le_div_iff₀ hnum]
    calc
      _ = ∑ _ : Fin (N+1), (lower N-(upper N)^2) := by simp [Nat.cast_succ,nsmul_eq_mul,mul_comm,lower,upper]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hterm i).1
  · rw [div_le_iff₀ hnum]
    calc
      _ ≤ ∑ _ : Fin (N+1), (upper N-(lower N)^2) := Finset.sum_le_sum fun i _ => (hterm i).2
      _ = _ := by simp [Nat.cast_succ,nsmul_eq_mul,mul_comm,lower,upper]; ring

end KPZJT
