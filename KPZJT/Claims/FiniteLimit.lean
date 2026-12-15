module

public import KPZJT.Defs.Brownian
public import KPZJT.Defs.FiniteScaling
public import KPZJT.Defs.SpectralContinuation
public import KPZJT.Claims.Finite
public import Mathlib.Analysis.Analytic.Basic
import KPZJT.Defs.FiniteSanity

@[expose] public section

open scoped Topology
open Filter Set
namespace KPZJT

/-- Manuscript eq:asep-limit-transform, L2943–2952. Eventually the floor mesh is
strict. The same mesh works for every complex tilt, and the continued quotient with
positive tree denominator equals the finite stationary height transform. -/
def ScaledRationalTransfer {L d} (p : Partition L d) (u v r s : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∃ mesh : FinitePartition N d,
    mesh.k = meshIndex p N ∧
    0 < (treeNormalizer N (qN L N) (complexRates (scaledRates L N u v r s))).re ∧
    ∀ lam : Fin d → ℂ,
      let tilt := fun i => -(epsilonN L N / 2 : ℝ) * lam i
      RationalTransfer mesh (qN L N) tilt ∧
      scaledTransferRatio p N u v r s lam =
        stationaryHeightTransform (N := N) (qN L N) (scaledRates L N u v r s) mesh.k tilt

/-- Manuscript eq:asep-limit-transform, L2943–2952. Each positive width eventually
spans at least one lattice step, simultaneously over the finitely many blocks. -/
theorem meshIndex_eventually_strictMono {L d} (p : Partition L d) (hL : 0 < L) :
    ∀ᶠ N in atTop, StrictMono (meshIndex p N) := by
  simp only [Fin.strictMono_iff_lt_succ, eventually_all]
  intro i
  have hwidth := sub_pos.mpr (p.strictMono i.castSucc_lt_succ)
  have hx : 0 ≤ p.x i.castSucc := p.left ▸ p.strictMono.monotone (Fin.zero_le _)
  obtain ⟨M, hM⟩ := exists_nat_gt (L / (p.x i.succ - p.x i.castSucc))
  filter_upwards [eventually_ge_atTop M] with N hN
  have hsize := (div_lt_iff₀ hwidth).mp (hM.trans_le (Nat.cast_le.mpr hN))
  unfold meshIndex
  apply Nat.le_floor
  rw [Nat.cast_succ]
  have hfloor := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg N) hx) hL.le)
  refine (add_le_add_left hfloor 1).trans ?_
  rw [div_add_one hL.ne', div_le_div_iff_of_pos_right hL]
  linarith

/-- Manuscript thm:finite-transfer, L2812–2824 and thm:asep-limit, L2935–2953.
Specialize the rational continuation to either scaling regime with tilt −ελ/2. -/
theorem FiniteTransferClaim.scaled (finite : FiniteTransferClaim) {L d} (p : Partition L d)
    {u v r s : ℝ} (regime : ASEPLimitRegime L u v r s) : ScaledRationalTransfer p u v r s := by
  have hpos : 0 < L ∧ 0 < r ∧ 0 < s := by
    rcases regime with ⟨hL, rfl, rfl⟩ | ⟨rfl, _, hr, hs⟩
    · exact ⟨hL, zero_lt_one, zero_lt_one⟩
    · exact ⟨zero_lt_one, hr, hs⟩
  filter_upwards [eventually_gt_atTop 0, meshIndex_eventually_strictMono p hpos.1] with N hN hstrict
  obtain ⟨first, last⟩ := meshIndex_endpoints p hpos.1 N
  let mesh : FinitePartition N d := ⟨meshIndex p N, first, last, hstrict⟩
  have physical := scaledRoots_physical (u := u) (v := v) hpos.1 hN hpos.2.1 hpos.2.2
  have transfer := finite hN mesh _ _ physical
  refine ⟨mesh, rfl, (transfer 0).2.2.1, fun lam => ?_⟩
  have h := (transfer (fun i => -(epsilonN L N / 2 : ℝ) * lam i)).2.2.2
  exact ⟨h.1, h.2.symm⟩

/-- Manuscript thm:asep-limit, L2935–2953. The two regimes share the same
static law and unique continued transfer limit, locally uniformly in complex tilts. -/
def ASEPLimitClaim : Prop :=
  ∀ {L : ℝ} (u v r s : ℝ), ASEPLimitRegime L u v r s →
    WeakProfileLimit (fun N => asepProfileLaw L N u v r s) (profileLaw L u v) ∧
    ∀ {d : ℕ} (p : Partition L d), ScaledRationalTransfer p u v r s ∧
    ∀ K : Set (Fin d → ℂ), IsCompact K →
      TendstoUniformlyOn (fun N lam => scaledTransferRatio p (N + 1) u v r s lam)
        (fun lam => brownianNumerator p u v lam / (brownianZ L u v : ℂ)) atTop K

/-- Manuscript thm:asep-limit-all and eq:walk-H, L3085–3121.
The Barnes limit comes with its continuation. The exact finite identity is multiplicative
even where the finite normalizer vanishes. -/
def ASEPLimitAllClaim : Prop :=
  ∀ {L : ℝ} (hL : 0 < L) {d : ℕ} (p : Partition L (d + 1)),
  ResolvedBarnes hL p ∧
  (∀ (N : ℕ), 0 < N → StrictMono (meshIndex p N) → ∀ (u v : ℝ) (lam : Fin (d + 1) → ℂ),
    scaledStepTransform p N u v lam *
        asepFiniteNumerator (oneBlock L hL) N u v (fun _ => 0) =
      asepFiniteNumerator p N u v lam) ∧
  (∀ N : ℕ, 0 < N → AnalyticOnNhd ℂ (fun z : ℂ × ℂ × (Fin (d + 1) → ℂ) =>
      asepFiniteNumerator p N z.1 z.2.1 z.2.2) Set.univ) ∧
  (∀ K : Set (ℂ × ℂ × (Fin (d + 1) → ℂ)), IsCompact K →
    (∃ M : ℝ, ∀ N : ℕ, 0 < N → ∀ z ∈ K,
      ‖asepFiniteNumerator p N z.1 z.2.1 z.2.2‖ ≤ M) ∧
    TendstoUniformlyOn
      (fun N z => asepFiniteNumerator p (N + 1) z.1 z.2.1 z.2.2)
      (fun z => barnesRegularized p z.1 z.2.1 z.2.2) atTop K ∧
    TendstoUniformlyOn
      (fun N z => asepFiniteNumerator p (N + 1) z.1 z.2.1 z.2.2)
      (fun z => brownianNumerator p z.1 z.2.1 z.2.2) atTop K) ∧
  (∀ K : Set (ℝ × ℝ × (Fin (d + 1) → ℂ)), IsCompact K →
    TendstoUniformlyOn
      (fun N z => scaledProfileTransform p (N + 1) z.1 z.2.1 z.2.2)
      (fun z => brownianNumerator p z.1 z.2.1 z.2.2 / (brownianZ L z.1 z.2.1 : ℂ))
      atTop K) ∧
  (∀ u v : ℝ,
    WeakProfileLimit (fun N => asepProfileLaw L N u v 1 1) (profileLaw L u v))

end KPZJT
