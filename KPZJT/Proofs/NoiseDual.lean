import KPZJT.Proofs.NoiseBlocks
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T R S a b p q : ℝ} {X Y : RV} {Z V : SHEField} {f g : Profile}

def Opposite (T : ℝ) (X : RV) (q R : ℝ) (Y : RV) :=
  ∀ u ∈ Ioc (q-R) q, ∀ c, leftSlope T X u c → rightSlope R Y (q-u) c

theorem opposite_reverse (hx : Cyl X) (hT : 0 < T) (hR : 0 < R) (hr : R ≤ q) (hq : q ≤ T) :
    Opposite T X q R (X ∘ reverseBlock T q R) :=
  fun _ hu _ h => h.reverse hx hT hR hq hr hu

theorem Opposite.block (h : Opposite S (X ∘ insertBlock T p S) (q-p) R Y)
    (hx : Cyl X) (hT : 0 < T) (hS : 0 < S) (hp : 0 ≤ p) (hp' : p+S ≤ T)
    (hr : R ≤ q-p) (hq : q ≤ p+S) : Opposite T X q R Y := by
  intro u hu c hc
  have hu' : u-p ∈ Ioc (q-p-R) (q-p) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hd := h (u-p) hu' c (hc.block hx hT hS hp hp' ⟨by linarith [hu.1],hu.2.trans hq⟩)
  rwa [sub_sub_sub_cancel_right] at hd

theorem Stable.pair_block (h : Stable L a b T f Z) (g' : Stable L a b R g V)
    (hL : 0 < L) (hT : 0 < T) (hR : 0 < R) (hr : R ≤ q) (hq : q ≤ T)
    (hx : Cyl X) (hy : Cyl Y) (hop : Opposite T X q R Y) :
    mass R Y * bil (h.motion hx q) (liftReal g) = bil (h.motion hx (q-R)) (g'.motion hy R) := by
  have hd (s : ℝ) (hs : s ∈ Ioc (q-R) q) :
      ∃ V, LeftTurn hL a b (h.motion hx) s V ∧ RightTurn hL a b (g'.motion hy) (q-s) V := by
    have hs' : s ∈ Ioc 0 T := ⟨lt_of_le_of_lt (sub_nonneg.mpr hr) hs.1,hs.2.trans hq⟩
    obtain ⟨c,hc,_⟩ := hx.hasLeft (L := L) hT hs'
    exact ⟨drift L c,h.motion_left hL hT hx hs' hc,g'.motion_right hL hR hy
      ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩ (hop s hs c hc)⟩
  have he := moving_bil (sub_le_self q hR.le) (h.motion_cont hx) (g'.motion_cont hy) hd
  rwa [sub_sub_cancel,g'.motion_zero,bil_swap _ (_ • _),bil_mul,bil_swap (liftReal g)] at he

theorem Stable.pair_start (h : Stable L a b T f Z) (g' : Stable L a b R g V)
    (hL : 0 < L) (hT : 0 < T) (hR : 0 < R) (hr : R ≤ T)
    (hx : Cyl X) (hy : Cyl Y) (hop : Opposite T X R R Y) :
    mass R Y * bil (h.motion hx R) (liftReal g) = mass T X * bil (liftReal f) (g'.motion hy R) := by
  rw [h.pair_block g' hL hT hR le_rfl hr hx hy hop,sub_self,h.motion_zero,bil_mul]

theorem test_ext {Y Z : RV} (hy : Integrable Y (noiseLaw T)) (hz : Integrable Z (noiseLaw T))
    (he : ∀ X, Cyl X → test T X Y = test T X Z) : Y =ᵐ[noiseLaw T] Z := by
  have eq : Y-Z =ᵐ[noiseLaw T] 0 := by
    refine phase_real_unique (hy.sub hz) fun X hx => ?_
    simp only [Pi.sub_apply,Complex.ofReal_sub,mul_sub]
    rw [integral_sub (test_int hx.linear hy) (test_int hx.linear hz)]
    exact sub_eq_zero.mpr (he X hx)
  exact eq.mono fun _ h => sub_eq_zero.mp h

theorem field_ext {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} {A B : Λ → C(U,Profile)}
    (h : ∀ r x, (fun ω => A ω r x) =ᵐ[μ] fun ω => B ω r x) : A =ᵐ[μ] B := by
  have he : (fun ω => (A ω).uncurry) =ᵐ[μ] fun ω => (B ω).uncurry :=
    continuous_ae_eq (U × U) (fun p => h p.1 p.2)
  exact he.mono fun ω hw => ContinuousMap.ext fun s => ContinuousMap.ext fun x =>
    DFunLike.congr_fun hw (s,x)

theorem Stable.unique (h : Stable L a b T f Z) (h' : Stable L a b T f V)
    (hL : 0 < L) (hT : 0 < T) : Z =ᵐ[noiseLaw T] V := by
  apply field_ext
  intro r x
  rcases r.2.1.eq_or_lt with hr|hr
  · have : r = 0 := Subtype.ext hr.symm
    subst r
    exact (h.1.2.2.1.trans h'.1.2.2.1.symm).fun_comp (fun z => z x)
  apply test_ext (h.1.int ..) (h'.1.int ..)
  intro X hx
  let R := T*r
  have hR : 0 < R := mul_pos hT hr
  have hrT := mul_le_of_le_one_right hT.le r.2.2
  have he : h.motion hx R = h'.motion hx R := by
    apply bil_ext
    intro g
    have hg := process_stable hL a b hR g
    have hy := hx.comp (reverse_cyl T R R)
    have hop := opposite_reverse hx hT hR le_rfl hrT
    apply mul_left_cancel₀ (mass_ne R hy.linear)
    rw [h.pair_start hg hL hT hR hrT hx hy hop,h'.pair_start hg hL hT hR hrT hx hy hop]
  have hh := DFunLike.congr_fun he x
  rwa [h.motion_apply,h'.motion_apply,Robin.motion,Robin.motion,show posTime T R = r from posTime_mul hT r] at hh

end KPZJT.Robin
