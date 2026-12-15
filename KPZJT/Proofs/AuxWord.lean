import KPZJT.Proofs.FiniteUSW
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace KPZJT.Aux

variable {q : ℝ} {R : BoundaryRoots} {w : List Bool → ℝ}


structure Fan (q : ℝ) (R : BoundaryRoots) : Prop where
  phys : physicalRoots q R
  ac : R.A * R.C < 1

structure Word (q : ℝ) (R : BoundaryRoots) (w : List Bool → ℝ) : Prop where
  fan : Fan q R
  base : 0 < w []
  bulk : ∀ l r, w (l ++ [true,false] ++ r) - q * w (l ++ [false,true] ++ r) =
    (1-q) * (w (l ++ [true] ++ r) + w (l ++ [false] ++ r))
  left : ∀ r, w (false :: r) + R.C * R.D * w (true :: r) = (1+R.C)*(1+R.D) * w r
  right : ∀ l, w (l ++ [true]) + R.A * R.B * w (l ++ [false]) = (1+R.A)*(1+R.B) * w l

theorem Fan.abcd (h : Fan q R) : R.A * R.B * R.C * R.D < 1 := by
  obtain ⟨_,_,a,c,b,b',d,d'⟩ := h.phys
  have hb : R.B*R.D ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ R.B+1) (by linarith : 0 ≤ -R.D)]
  have hac := h.ac
  nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg a c)]

theorem Fan.reg (h : Fan q R) : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q := by
  have ha := h.abcd
  rw [qCollision]
  split
  · intro he
    apply ha.ne
    exact_mod_cast (mem_singleton_iff.mp he)
  rintro ⟨k,hk⟩
  have hq : 0 < q := lt_of_le_of_ne h.phys.1 (Ne.symm (by assumption))
  have he : (q:ℂ)^k * (R.A * (R.B:ℂ)*R.C*R.D) = 1 := by
    rw [← hk,mul_inv_cancel₀ (by exact_mod_cast pow_ne_zero k hq.ne')]
  have he' : q^k*(R.A*R.B*R.C*R.D) = 1 := by exact_mod_cast he
  exact (mul_lt_mul_of_pos_left ha (pow_pos hq k)).not_ge
    (by rw [he',mul_one]; exact pow_le_one₀ hq.le h.phys.2.1.le)

theorem Fan.word (h : Fan q R) : ∃ w, Word q R w := by
  obtain ⟨f,h0,hb,hl,hr⟩ := exists_usw_word h.phys h.reg
  let w := fun l => (1-q)^l.length * (f l).re
  refine ⟨w,h,by simp [w,h0],?_,?_,?_⟩
  · intro l r
    have he := congrArg Complex.re (hb l r)
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re] at he
    simp only [w,List.length_append,List.length_cons,List.length_nil,zero_add,pow_add,pow_one]
    linear_combination ((1-q)^l.length * (1-q)^2 * (1-q)^r.length) * he
  · intro r
    have he := congrArg Complex.re (hl r)
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,rootRates] at he
    obtain ⟨_,hq,_,hc,_,_,hd,_⟩ := h.phys
    have h1 : 0 < 1+R.D := by linarith
    field_simp at he
    simp only [w,List.length_cons,pow_succ]
    linear_combination (1-q)^r.length * he
  intro l
  have he := congrArg Complex.re (hr l)
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,rootRates] at he
  obtain ⟨_,hq,ha,_,hb',_⟩ := h.phys
  have h1 : 0 < 1+R.B := by linarith
  field_simp at he
  simp only [w,List.length_append,List.length_cons,List.length_nil,zero_add,pow_succ]
  linear_combination (1-q)^l.length * he

def Z (w : List Bool → ℝ) (N : ℕ) := ∑ τ : Configuration N, w (List.ofFn τ)

theorem Word.mass (h : Word q R w) {N : ℕ} (τ : Configuration N) :
    w (List.ofFn τ) = Z w N * asepMass q (rootRates q R) τ := by
  by_cases hn : N = 0
  · subst N
    have ht := sum_asepMass_eq_one (N:=0) (rootRates_physical h.fan.phys)
    rw [Fintype.sum_unique] at ht
    rw [Z,Fintype.sum_unique]
    have ha : asepMass q (rootRates q R) τ = 1 := (congrArg _ (Subsingleton.elim τ _)).trans ht
    rw [ha,mul_one]
    simp
  let W := fun l => (w l : ℂ)
  have hs := sum_dehp_weight_generator (Nat.pos_of_ne_zero hn) q
    (complexRates (rootRates q R)) (↑(1-q:ℝ)) W
  have he := stationaryWeights_eq_mass_mul (rootRates_physical h.fan.phys)
    (fun η : Configuration N => W (List.ofFn η)) (hs ?_ ?_ ?_) τ
  · unfold W at he
    rw [← Complex.ofReal_sum,← Complex.ofReal_mul] at he
    exact Complex.ofReal_injective he
  · intro l r
    dsimp only [W]
    exact_mod_cast h.bulk l r
  · intro r
    change ((rootRates q R).α:ℂ) * (w (false::r) : ℂ) -
      ((rootRates q R).γ:ℂ) * (w (true::r) : ℂ) = _ * (w r : ℂ)
    norm_cast
    obtain ⟨_,_,_,hc,_,_,hd,_⟩ := h.fan.phys
    have h1 : 0 < 1+R.D := by linarith
    simp only [rootRates]
    field_simp
    linear_combination h.left r
  intro l
  change ((rootRates q R).β:ℂ) * (w (l++[true]) : ℂ) -
    ((rootRates q R).δ:ℂ) * (w (l++[false]) : ℂ) = _ * (w l : ℂ)
  norm_cast
  obtain ⟨_,_,ha,_,hb,_⟩ := h.fan.phys
  have h1 : 0 < 1+R.B := by linarith
  simp only [rootRates]
  field_simp
  linear_combination h.right l

end KPZJT.Aux
