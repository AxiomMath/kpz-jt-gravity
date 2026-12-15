import KPZJT.Proofs.FiniteWalkMellin
import KPZJT.Proofs.FiniteDEHP

open scoped BigOperators

namespace KPZJT

/-- The Enaud–Derrida matrices after moving the factor `b^n` from the terminal
vector into the transitions. This leaves a bounded terminal vector. -/
noncomputable def edBracket (q : ℝ) (n : ℕ) : ℂ := 1 - (q : ℂ)^n

noncomputable def edLetter (q b : ℝ) (occupied : Bool) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun f n := edBracket q n * (f n + if occupied then (b : ℂ) * f (n+1) else (b : ℂ)⁻¹ * f (n-1))
  map_add' f g := by ext n; cases occupied <;> simp <;> ring
  map_smul' c f := by ext n; cases occupied <;> simp <;> ring

@[simp] theorem edLetter_true (q b : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    edLetter q b true f n = edBracket q n * (f n + (b : ℂ) * f (n+1)) := rfl

@[simp] theorem edLetter_false (q b : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    edLetter q b false f n = edBracket q n * (f n + (b : ℂ)⁻¹ * f (n-1)) := rfl

@[simp] theorem edBracket_zero (q : ℝ) : edBracket q 0 = 0 := by simp [edBracket]

@[simp] theorem edLetter_zero (q b : ℝ) (j : Bool) (f : ℕ → ℂ) :
    edLetter q b j f 0 = 0 := by cases j <;> simp

private theorem edBracket_rec (q : ℝ) (n : ℕ) :
    edBracket q (n+1) - (q : ℂ) * edBracket q n = 1 - (q : ℂ) := by
  simp only [edBracket,pow_succ]
  ring

noncomputable def edWord (q b : ℝ) : List Bool → Module.End ℂ (ℕ → ℂ)
  | [] => 1
  | j :: w => edLetter q b j * edWord q b w

@[simp] theorem edWord_cons (q b : ℝ) (j : Bool) (w : List Bool) (f : ℕ → ℂ) :
    edWord q b (j :: w) f = edLetter q b j (edWord q b w f) := rfl

@[simp] theorem edWord_terminal_zero (q b : ℝ) (w : List Bool) :
    edWord q b w (edBracket q) 0 = 0 := by cases w <;> simp [edWord]

theorem edWord_append (q b : ℝ) (l r : List Bool) :
    edWord q b (l ++ r) = edWord q b l * edWord q b r := by
  induction l with
  | nil => simp [edWord]
  | cons j l ih => simp [edWord, ih, mul_assoc]

private theorem edLetter_dehp {q b : ℝ} (hb : b ≠ 0) :
    edLetter q b true * edLetter q b false - (q : ℂ) • (edLetter q b false * edLetter q b true) =
      (1 - (q : ℂ)) • (edLetter q b true + edLetter q b false) := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  ext f n
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases n with
  | zero => simp
  | succ n =>
    simp only [edLetter_true,edLetter_false,Nat.add_sub_cancel]
    have h₀ := edBracket_rec q n
    have h₁ := edBracket_rec q (n+1)
    field_simp
    linear_combination (b:ℂ) * edBracket q (n+1) *
      (f (n+1) + (b:ℂ) * f (n+2))*h₁ +
      edBracket q (n+1) * ((b:ℂ) * f (n+1) + f n)*h₀

theorem edWord_dehp {q b : ℝ} (hb : b ≠ 0) (l r : List Bool) :
    edWord q b (l ++ [true, false] ++ r) - (q : ℂ) • edWord q b (l ++ [false, true] ++ r) =
      (1 - (q : ℂ)) • (edWord q b (l ++ [true] ++ r) + edWord q b (l ++ [false] ++ r)) := by
  have h := congrArg (fun op => edWord q b l * op * edWord q b r) (edLetter_dehp (q := q) hb)
  simpa only [edWord_append, edWord, mul_one, mul_sub, sub_mul, mul_add,
    add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] using h

theorem norm_edBracket_le_one {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    ‖edBracket q n‖ ≤ 1 := by
  rw [edBracket,← Complex.ofReal_pow,← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hq hq₁))]
  exact sub_le_self _ (pow_nonneg hq _)

private def EDBounded (f : ℕ → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C

private theorem edLetter_bounded {q b : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (j : Bool)
    {f : ℕ → ℂ} (hf : EDBounded f) : EDBounded (edLetter q b j f) := by
  obtain ⟨C,hC,h⟩ := hf
  let c : ℂ := if j then b else (b : ℂ)⁻¹
  refine ⟨C+‖c‖*C,by positivity,fun n => ?_⟩
  have he (m : ℕ) : ‖f n + c * f m‖ ≤ C + ‖c‖ * C := by
    refine (norm_add_le ..).trans (add_le_add (h n) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h m) (norm_nonneg _)
  cases j <;> 
    simp only [edLetter_false,edLetter_true,norm_mul] <;>
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_edBracket_le_one hq hq₁ n)).trans (he _)

private theorem edWord_bounded {q b : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (w : List Bool) :
    EDBounded (edWord q b w (edBracket q)) := by
  induction w with
  | nil => exact ⟨1,zero_le_one,norm_edBracket_le_one hq hq₁⟩
  | cons j w ih =>
    change EDBounded (edLetter q b j (edWord q b w (edBracket q)))
    exact edLetter_bounded (b := b) hq hq₁ j ih

private theorem edSummable {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) {f : ℕ → ℂ} (hf : EDBounded f) :
    Summable (fun n => (p : ℂ)^n * f n) := by
  obtain ⟨C,hC,h⟩ := hf
  have hS : Summable (fun n : ℕ => p^n * C) := (summable_geometric_of_lt_one hp hp₁).mul_right C
  refine hS.of_norm_bounded (fun n => ?_)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h n) (pow_nonneg hp n)

noncomputable def edWeight (q a b : ℝ) (w : List Bool) : ℂ :=
  ∑' n, ((a*b : ℝ) : ℂ)^n * edWord q b w (edBracket q) n

private theorem edWeight_hasSum {q a b : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hp : 0 ≤ a*b) (hp₁ : a*b < 1) (w : List Bool) :
    HasSum (fun n => ((a*b : ℝ) : ℂ)^n * edWord q b w (edBracket q) n) (edWeight q a b w) :=
  (edSummable hp hp₁ (edWord_bounded hq hq₁.le w)).hasSum

private theorem edWeight_bulk {q a b : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (hb : b ≠ 0)
    (hp : 0 ≤ a*b) (hp₁ : a*b < 1) (l r : List Bool) :
    edWeight q a b (l ++ [true,false] ++ r) - (q:ℂ) * edWeight q a b (l ++ [false,true] ++ r) =
      (1-(q:ℂ)) * (edWeight q a b (l ++ [true] ++ r) + edWeight q a b (l ++ [false] ++ r)) := by
  let F (w : List Bool) (n : ℕ) := ((a*b : ℝ) : ℂ)^n * edWord q b w (edBracket q) n
  have hs (w) : HasSum (F w) (edWeight q a b w) := edWeight_hasSum hq hq₁ hp hp₁ w
  have hleft := (hs (l ++ [true,false] ++ r)).sub ((hs (l ++ [false,true] ++ r)).mul_left (q:ℂ))
  have hright := ((hs (l ++ [true] ++ r)).add (hs (l ++ [false] ++ r))).mul_left (1-(q:ℂ))
  apply hleft.unique (hright.congr_fun ?_)
  intro n
  have hn := congrFun (LinearMap.congr_fun (edWord_dehp (q := q) hb l r) (edBracket q)) n
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hn ⊢
  dsimp only [F]
  linear_combination ((a*b : ℝ) : ℂ)^n * hn

noncomputable def edRates (q a b : ℝ) : BoundaryRates ℝ :=
  ⟨(1+a)⁻¹, (1+b)⁻¹, q*a*(1+a)⁻¹, q*b*(1+b)⁻¹⟩

private theorem edRates_eq_rootRates {q : ℝ} (hq : q < 1) (a b : ℝ) :
    edRates q a b = rootRates q ⟨b,-q,a,-q⟩ := by
  have h : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have F (x : ℝ) : (1+x)⁻¹ = (1-q) / ((1+x)*(1+ -q)) := by
    rw [← sub_eq_add_neg, mul_comm, div_mul_eq_div_div, div_self h, one_div]
  rw [edRates,rootRates]
  simp only [F a,F b]
  congr 1 <;> ring

theorem scaledRates_eq_edRates {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) (u v : ℝ) :
    scaledRates L N u v 1 1 = edRates (qN L N) ((qN L N)^u) ((qN L N)^v) := by
  have hq := (scaledRoots_physical (u := u) (v := v) hL hN zero_lt_one zero_lt_one).2.1
  rw [edRates_eq_rootRates hq,scaledRates,scaledRoots,Real.rpow_one]

private theorem edLetter_right {q b : ℝ} (hb : 0 < b) :
    (Complex.ofReal ((1+b)⁻¹)) • edLetter q b true (edBracket q) -
      (Complex.ofReal (q*b*(1+b)⁻¹)) • edLetter q b false (edBracket q) =
      (1-(q:ℂ)) • edBracket q := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hb₁ : 1 + (b : ℂ) ≠ 0 := by exact_mod_cast (show 1+b ≠ 0 by positivity)
  ext n
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,edLetter_true,edLetter_false,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h₀ := edBracket_rec q n
    have h₁ := edBracket_rec q (n+1)
    field_simp
    linear_combination edBracket q (n+1) * (h₀ + (b:ℂ) * h₁)

private theorem edWeight_right {q a b : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (ha : 0 < a) (hb : 0 < b) (hp₁ : a*b < 1) (l : List Bool) :
    ((edRates q a b).β : ℂ) * edWeight q a b (l ++ [true]) -
      ((edRates q a b).δ : ℂ) * edWeight q a b (l ++ [false]) =
      (1-(q:ℂ)) * edWeight q a b l := by
  let β := ((edRates q a b).β : ℂ)
  let δ := ((edRates q a b).δ : ℂ)
  let F (w : List Bool) (n : ℕ) := ((a*b : ℝ) : ℂ)^n * edWord q b w (edBracket q) n
  have hs (w) : HasSum (F w) (edWeight q a b w) := edWeight_hasSum hq hq₁ (mul_nonneg ha.le hb.le) hp₁ w
  have hleft := ((hs (l ++ [true])).mul_left β).sub ((hs (l ++ [false])).mul_left δ)
  have hright := (hs l).mul_left (1-(q:ℂ))
  have he : (fun n => β * F (l ++ [true]) n - δ * F (l ++ [false]) n) =
      fun n => (1-(q:ℂ)) * F l n := by
    funext n
    have hn := congrFun (congrArg (edWord q b l) (edLetter_right (q := q) hb)) n
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hn
    simp only [F,edWord_append,edWord,mul_apply_eq_comp,one_apply_eq_self]
    dsimp only [β,δ,edRates]
    linear_combination ((a*b : ℝ) : ℂ)^n * hn
  change HasSum (fun n => β * F (l ++ [true]) n - δ * F (l ++ [false]) n) _ at hleft
  rw [he] at hleft
  exact hleft.unique hright

private theorem EDBounded.mul {f g : ℕ → ℂ} (hf : EDBounded f) (hg : EDBounded g) :
    EDBounded (fun n => f n * g n) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨A*B,mul_nonneg hA hB,fun n => by
    rw [norm_mul]
    exact mul_le_mul (ha n) (hb n) (norm_nonneg _) hA⟩

private theorem EDBounded.comp {f : ℕ → ℂ} (hf : EDBounded f) (j : ℕ → ℕ) :
    EDBounded (fun n => f (j n)) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,fun n => h (j n)⟩

private theorem EDBounded.scale (c : ℂ) {f : ℕ → ℂ} (hf : EDBounded f) :
    EDBounded (fun n => c * f n) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨‖c‖*C,by positivity,fun n => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg c)⟩

private theorem edLetter_dual_hasSum {q a b : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (ha : 0 < a) (hb : 0 < b) (hp₁ : a*b < 1) {f : ℕ → ℂ} (hf : EDBounded f) :
    HasSum (fun n => ((a*b : ℝ) : ℂ)^n * (edBracket q n + (a:ℂ)*edBracket q (n+1)) * f n)
      (∑' n, ((a*b : ℝ) : ℂ)^n * edLetter q b false f n) ∧
    HasSum (fun n => ((a*b : ℝ) : ℂ)^n * (edBracket q n + (a:ℂ)⁻¹*edBracket q (n-1)) * f n)
      (∑' n, ((a*b : ℝ) : ℂ)^n * edLetter q b true f n) := by
  let W (n : ℕ) := ((a*b : ℝ) : ℂ)^n
  let J := edBracket q
  let p (n : ℕ) := W n * (J n * f n)
  let d (n : ℕ) := W n * (J n * ((b:ℂ)⁻¹*f (n-1)))
  let u (n : ℕ) := W n * (J n * ((b:ℂ)*f (n+1)))
  let dT (n : ℕ) := W n * ((a:ℂ)*J (n+1) * f n)
  let uT (n : ℕ) := W n * ((a:ℂ)⁻¹*J (n-1) * f n)
  have hs {g : ℕ → ℂ} (hg : EDBounded g) : Summable (fun n => W n * g n) :=
    edSummable (mul_nonneg ha.le hb.le) hp₁ hg
  have hJ : EDBounded J := ⟨1,zero_le_one,norm_edBracket_le_one hq hq₁.le⟩
  have hp : Summable p := hs (hJ.mul hf)
  have hd : Summable d := hs (hJ.mul ((hf.comp (· - 1)).scale _))
  have hu : Summable u := hs (hJ.mul ((hf.comp (· + 1)).scale _))
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hd' (n : ℕ) : d (n+1) = dT n := by
    simp only [d,dT,W,Nat.add_sub_cancel,pow_succ,Complex.ofReal_mul]
    field_simp
  have hu' (n : ℕ) : u n = uT (n+1) := by
    simp only [u,uT,W,Nat.add_sub_cancel,pow_succ,Complex.ofReal_mul]
    field_simp
  have hdT : Summable dT := ((summable_nat_add_iff 1).mpr hd).congr hd'
  have huT : Summable uT := (summable_nat_add_iff 1).mp (hu.congr hu')
  have hdEq : (∑' n, d n) = ∑' n, dT n := by
    rw [hd.tsum_eq_zero_add,show d 0 = 0 by simp [d,J],zero_add]
    exact tsum_congr hd'
  have huEq : (∑' n, u n) = ∑' n, uT n := by
    rw [huT.tsum_eq_zero_add,show uT 0 = 0 by simp [uT,J],zero_add]
    exact tsum_congr hu'
  constructor
  · have he (n : ℕ) : W n * edLetter q b false f n = p n + d n := by simp [p,d,J,mul_add]
    have H : (∑' n, W n * edLetter q b false f n) = (∑' n, p n) + ∑' n, dT n := by
      simp_rw [he]
      rw [hp.tsum_add hd,hdEq]
    change HasSum _ (∑' n, W n * edLetter q b false f n)
    rw [H]
    refine (hp.hasSum.add hdT.hasSum).congr_fun fun n => ?_
    dsimp only [p,dT,J,W]
    ring
  · have he (n : ℕ) : W n * edLetter q b true f n = p n + u n := by simp [p,u,J,mul_add]
    have H : (∑' n, W n * edLetter q b true f n) = (∑' n, p n) + ∑' n, uT n := by
      simp_rw [he]
      rw [hp.tsum_add hu,huEq]
    change HasSum _ (∑' n, W n * edLetter q b true f n)
    rw [H]
    refine (hp.hasSum.add huT.hasSum).congr_fun fun n => ?_
    dsimp only [p,uT,J,W]
    ring

private theorem edWeight_left {q a b : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (ha : 0 < a) (hb : 0 < b) (hp₁ : a*b < 1) (w : List Bool) :
    ((edRates q a b).α : ℂ) * edWeight q a b (false :: w) -
      ((edRates q a b).γ : ℂ) * edWeight q a b (true :: w) =
      (1-(q:ℂ)) * edWeight q a b w := by
  let α := ((edRates q a b).α : ℂ)
  let γ := ((edRates q a b).γ : ℂ)
  let f := edWord q b w (edBracket q)
  let W (n : ℕ) := ((a*b : ℝ) : ℂ)^n
  let E (n : ℕ) := W n * (edBracket q n + (a:ℂ)*edBracket q (n+1)) * f n
  let D (n : ℕ) := W n * (edBracket q n + (a:ℂ)⁻¹*edBracket q (n-1)) * f n
  obtain ⟨hE,hD⟩ := edLetter_dual_hasSum hq hq₁ ha hb hp₁ (edWord_bounded hq hq₁.le w)
  change HasSum E (edWeight q a b (false :: w)) at hE
  change HasSum D (edWeight q a b (true :: w)) at hD
  have ht := ((hE.mul_left α).sub (hD.mul_left γ))
  have hr := (edWeight_hasSum hq hq₁ (mul_nonneg ha.le hb.le) hp₁ w).mul_left (1-(q:ℂ))
  apply ht.unique (hr.congr_fun ?_)
  intro n
  change α * E n - γ * D n = (1-(q:ℂ)) * (W n * f n)
  cases n with
  | zero => simp [E,D,f]
  | succ n =>
    have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have ha₁ : 1 + (a:ℂ) ≠ 0 := by exact_mod_cast (show 1+a ≠ 0 by positivity)
    simp only [E,D,α,γ,edRates,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_add,Complex.ofReal_one,Nat.add_sub_cancel]
    have h₀ := edBracket_rec q n
    have h₁ := edBracket_rec q (n+1)
    field_simp
    linear_combination W (n+1) * f (n+1) * (h₀ + (a:ℂ)*h₁)

theorem edWeight_stationary {N : ℕ} (hN : 0 < N) {q a b : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (ha : 0 < a) (hb : 0 < b) (hp₁ : a*b < 1) (τ : Configuration N) :
    edWeight q a b (List.ofFn τ) = dehpNormalizer N (edWeight q a b) *
      (asepMass q (edRates q a b) τ : ℂ) := by
  have hR : physicalRates q (edRates q a b) := by
    refine ⟨hq,hq₁,?_,?_,?_,?_⟩ <;> dsimp only [edRates] <;> positivity
  refine stationaryWeights_eq_mass_mul hR (fun η => edWeight q a b (List.ofFn η)) ?_ τ
  exact sum_dehp_weight_generator hN (q:ℂ) (complexRates (edRates q a b)) (1-(q:ℂ)) _
    (edWeight_bulk hq hq₁ hb.ne' (mul_nonneg ha.le hb.le) hp₁)
    (edWeight_left hq hq₁ ha hb hp₁) (edWeight_right hq hq₁ ha hb hp₁)

end KPZJT
