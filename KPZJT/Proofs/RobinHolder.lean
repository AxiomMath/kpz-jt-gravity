import KPZJT.Proofs.RobinSpace
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {F G : Heat} {T t L : ℝ}

theorem spatial_join (hT : 0 < T) (hf : Good F) (hg : Good G) (hs : Spatial T F)
    (i : U) : Spatial T (join i F G) := by
  obtain ⟨A,hA,hf'⟩ := hs
  obtain ⟨B,hB,hg'⟩ := hg.bound T hT
  let M := ∫ r, major r ∂dR
  refine ⟨A * B * (|M|+1) * Real.sqrt T,by positivity,fun t ht htT x y z => ?_⟩
  let D := A * Real.sqrt (dist x y)
  let C := D * B / root4 t
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 ≤ C := div_nonneg (by positivity) (root4_pos ht).le
  have h (w : U) := (ii_unit ht _).mp (node_int hf hg ht i w z)
  rw [join_eq ht,join_eq ht,← integral_sub (h x) (h y)]
  have hb : (∫ r, C * major r ∂dR) ≤
      A * B * (|M|+1) * Real.sqrt T * Real.sqrt (dist x y) / (Real.sqrt t * root4 t) := by
    rw [integral_const_mul]
    change C * M ≤ _
    apply (mul_le_mul_of_nonneg_left (by linarith [le_abs_self M] : M ≤ |M|+1) hC).trans
    unfold C D
    have hrt := root4_pos ht
    field_simp
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htT) (by positivity)
  refine le_trans (norm_integral_le_of_norm_le (major_int.const_mul C) ?_) hb
  filter_upwards [aeR] with r hr
  have hu := mul_pos ht hr.1
  have hv := sub_frac ht hr
  simp only [node,← mul_sub,← sub_mul,norm_mul,Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hf' _ hv (by linarith) x y i)
    (hg' _ hu (by linarith) i z) (norm_nonneg _) (div_nonneg hD
      (mul_nonneg (Real.sqrt_nonneg _) (root4_pos hv).le))) ht.le).trans_eq ?_
  change t * (D / _ * _) = _
  have h4 : root4 (t-t*r) = root4 t * root4 (1-r) := by
    rw [← root4_mul ht.le]; ring_nf
  calc
    _ = t * (D / Real.sqrt (t-t*r) * (B / Real.sqrt (t*r))) / root4 (t-t*r) := by ring
    _ = _ := by
      rw [frac_prod ht hr,h4]
      unfold C major
      ring

theorem spatial_combine (hf : Spatial T F) (hg : Spatial T G) (a b : ℝ) :
    Spatial T (fun t x y => a * F t x y + b * G t x y) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨‖a‖*A+‖b‖*B+1,by positivity,fun t ht htT x y z => ?_⟩
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hf t ht htT x y z) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hg t ht htT x y z) (norm_nonneg _))).trans
  rw [add_mul,add_div]
  refine le_add_of_le_of_nonneg (le_of_eq (by ring)) ?_
  have := root4_pos ht
  positivity

theorem K_spatial (hL : 0 < L) (hT : 0 < T) (a b : ℝ) : Spatial T (K L a b) := by
  have hn := N_spatial hL hT
  have hj := spatial_join hT (good_N hL) (good_K hL a b) hn
  have hw := spatial_combine (hj 0) (hj 1) (slope L a) (slope L b)
  obtain ⟨C,hC,h⟩ := spatial_combine hn hw 1 1
  refine ⟨C,hC,fun t ht htT x y z => ?_⟩
  rw [duhamel hL a b ht,duhamel hL a b ht y z]
  simpa only [one_mul,wall] using h t ht htT x y z

end KPZJT.Robin
