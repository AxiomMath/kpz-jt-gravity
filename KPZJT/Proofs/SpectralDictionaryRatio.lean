module

public import KPZJT.Proofs.SpectralDictionary
public import KPZJT.Claims.FiniteLimit
public import KPZJT.Claims.SpectralContour
public import KPZJT.Claims.Amplitude
import KPZJT.Defs.FiniteSanity

public section

open Filter Set
open scoped Topology BigOperators

namespace KPZJT

private theorem heightGenerating_eq_transform {N d : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (k : Fin (d+1) → ℕ) (eps : ℝ) (lam : Fin d → ℂ) :
    stationaryHeightGenerating (N := N) q R k (fun i => dictionaryExp eps (lam i)) =
      stationaryHeightTransform (N := N) q R k (fun i => -(eps/2 : ℝ) * lam i) := by
  unfold stationaryHeightGenerating stationaryHeightTransform heightObservable
  apply Finset.sum_congr rfl
  intro τ _
  simp only [dictionaryExp, ← Complex.exp_int_mul, ← Complex.exp_sum]
  congr 2
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem dictionaryHeightCenter_eq {d : ℕ} (eps : ℝ)
    (lam : Fin d → ℂ) (m : Fin d → ℕ) :
    (∏ i, (dictionaryExp eps (lam i))^(-(m i : ℤ))) =
      Complex.exp (-(eps : ℂ)/2 * ∑ i, lam i * m i) := by
  simp only [dictionaryExp, ← Complex.exp_int_mul, ← Complex.exp_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem dictionaryRatioClaim_of_limits (finite : MainQContourClaim)
    (grading : AWHeightGradingClaim) (asep : ASEPLimitClaim)
    (amp : AmplitudeClaim) (barnes : BarnesContourClaim)
    {L : ℝ} {d : ℕ} (hL : 0 < L) (x : Partition L (d+1))
    {u v r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    DictionaryRatioClaim hL x u v r s := by
  intro regime lam hReg
  let ℓ : Fin (d+1) → ℂ := fun i => (lam i : ℂ)
  obtain ⟨hb0, hBarnes⟩ := (barnes L hL d x).2.2.2.2.2 u v ℓ
  refine ⟨hb0, ?_⟩
  obtain ⟨hm, hlim⟩ := (asep u v r s regime).2 x
  obtain ⟨_, _, _, _, _, _, hA, hT⟩ := amp.2 hL x
  obtain ⟨_, _, hDen, hT⟩ := hT u v ℓ
  rw [hA, hDen] at hT
  have hLimit : Tendsto (fun N => scaledTransferRatio x N u v r s ℓ) atTop
      (𝓝 (stationaryTransform x u v ℓ)) := by
    rw [hT, ← tendsto_add_atTop_iff_nat 1]
    exact (hlim {ℓ} isCompact_singleton).tendsto_at (mem_singleton ℓ)
  classical
  let P : ℕ → ℂ × ℂ → Prop := fun N J =>
    AWCommonValue (qN L N) (scaledRoots L N u v r s) (blockSize (meshIndex x N))
      (fun i => dictionaryExp (epsilonN L N) (lam i)) J.1 ∧
    AWCommonValue (d := 0) (qN L N) (scaledRoots L N u v r s) (fun _ => N) (fun _ => 1) J.2 ∧
    J.2 ≠ 0 ∧
    dictionaryCenteredRatio (epsilonN L N) (blockSize (meshIndex x N)) lam J.1 J.2 =
      scaledTransferRatio x N u v r s ℓ
  have hP : ∀ᶠ N in atTop, ∃ J, P N J := by
    filter_upwards [hm, eventually_gt_atTop 0] with N hM hN
    obtain ⟨mesh, hMesh, _, hScaled⟩ := hM
    have he : 0 < epsilonN L N := by
      unfold epsilonN
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hL (by exact_mod_cast hN)))
    have hp := scaledRoots_physical (u := u) (v := v) hL hN hr hs
    obtain ⟨_, hRoots, hTilts⟩ := (dictionaryFiniteRegular_iff he hr hs lam).2 hReg
    obtain ⟨J, J₁, hJ, hJ₁, hJne, hOcc, _⟩ := finite hN mesh _ _ _ hp hRoots hTilts
    refine ⟨(J, J₁), ?_, hJ₁, hJne, ?_⟩
    · simpa only [← hMesh] using hJ
    · change dictionaryCenteredRatio (epsilonN L N) (blockSize (meshIndex x N)) lam J J₁ =
        scaledTransferRatio x N u v r s ℓ
      rw [← hMesh, (hScaled ℓ).2, ← heightGenerating_eq_transform, scaledRates]
      rw [grading hN mesh (qN L N) (scaledRoots L N u v r s)
        (fun i => dictionaryExp (epsilonN L N) (ℓ i)) hp (fun i => Complex.exp_ne_zero _),
        dictionaryHeightCenter_eq]
      dsimp only [ℓ]
      rw [hOcc]
      simp only [dictionaryCenteredRatio, mul_div_assoc]
  let J : ℕ → ℂ × ℂ := fun N => if h : ∃ v, P N v then Classical.choose h else (0, 0)
  have hJ : ∀ᶠ N in atTop, P N (J N) := by
    filter_upwards [hP] with N h
    simpa only [J, dite_eq_left h] using Classical.choose_spec h
  refine ⟨fun N => (J N).1, fun N => (J N).2,
    hJ.mono (fun N h => ⟨h.1, h.2.1, h.2.2.1⟩), ?_, hBarnes⟩
  rw [hBarnes]
  exact hLimit.congr' (hJ.mono fun N h => h.2.2.2.symm)

end KPZJT
