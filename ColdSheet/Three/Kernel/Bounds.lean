/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Periodic
import ColdSheet.Three.Kernel.Mollifier
import ColdSheet.Three.Interfaces

/-! The bounds including zero scale follow from the local splitting and oddness.
No elliptic estimate or distribution identity enters this argument. -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff Convolution
namespace ColdSheet.Three.Kernel

variable {K : Field} {χ : Potential}

theorem avg_smooth {s : ℝ} (hs : 0 < s) (hK : LocallyIntegrable K) (hχ : Mollifier χ) :
    ContDiff ℝ ∞ (avg K χ s) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (avg_smooth_pos hK hχ hs x).comp x (contDiffAt_const.prodMk contDiffAt_id)

attribute [local instance] volume_neg

theorem avg_add {H : Field} {s : ℝ} (hs : 0 ≤ s)
    (hK : LocallyIntegrable K) (hH : LocallyIntegrable H) (hχ : Mollifier χ) :
    avg (K + H) χ s = avg K χ s + avg H χ s := by
  rcases eq_or_lt_of_le hs with hu|hu
  · subst s
    rw [avg_zero hχ, avg_zero hχ, avg_zero hχ]
  have hc : HasCompactSupport (scaled χ s) :=
    exists_compact_iff_hasCompactSupport.mp
      ⟨_, isCompact_closedBall (0 : E) (s+1),
        fun _ hz => scaled_support hu (lt_add_one s) hχ hz⟩
  have hsc : Continuous (scaled χ s) := by
    unfold scaled
    exact continuous_const.mul (hχ.1.continuous.comp (show Continuous (fun z : E => s⁻¹ • z) by fun_prop))
  have he : ∀ f : Field, LocallyIntegrable f →
      ConvolutionExists (scaled χ s) f (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    fun _ hf => hc.convolutionExists_left _ hsc hf
  funext x
  rw [Pi.add_apply, avg_eq hu, avg_eq hu, avg_eq hu]
  exact (he _ hK x).distrib_add (he _ hH x)

theorem avg_K₀_scale (χ : Potential) (r : ℝ) (hr : 0 < r) (s : ℝ) (x : E) :
    avg K₀ χ (r*s) (r • x) = (r^2)⁻¹ • avg K₀ χ s x := by
  unfold avg
  rw [← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [mul_smul, ← smul_sub, scale_K₀ hr, smul_comm]

theorem avg_K₀_shell (hχ : Mollifier χ) (p : ℝ × E) (hp : p ∈ shell) :
    ContDiffAt ℝ ∞ (Function.uncurry (avg K₀ χ)) p := by
  rcases p with ⟨s,x⟩
  rcases eq_or_lt_of_le hp.1 with he|hs
  · change (0 : ℝ) = s at he
    subst s
    have hx : x ≠ 0 := by
      intro he
      simp [shell, he] at hp
    exact avg_smooth_zero ((eventually_ne_nhds hx).mono fun _ hz => smooth_K₀ hz) hχ
  exact avg_smooth_pos local_K₀ hχ hs x

theorem bounds_of_regular
    (hp : Periodic3 K) (hr : ContDiffAt ℝ ∞ (K - K₀) 0)
    (hK : ∀ z, proj z ≠ 0 → ContDiffAt ℝ ∞ K z)
    (hχ : Mollifier χ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      0 < s + td x 0 → ‖iteratedFDeriv ℝ j (avg K χ s) x‖ ≤ C / (s + td x 0) ^ (2+j) := by
  have hrL := (local_kernel hp hr hK).sub local_K₀
  have hc : ∀ p ∈ (Icc (0 : ℝ) 1) ×ˢ centered,
      ContDiffAt ℝ ∞ (Function.uncurry (avg (K - K₀) χ)) p := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    change s ∈ Icc (0 : ℝ) 1 at hs
    rcases eq_or_lt_of_le hs.1 with he|ht
    · subst s
      exact avg_smooth_zero (smooth_residual hr hK hx) hχ
    exact avg_smooth_pos hrL hχ ht x
  obtain ⟨B,hB,hR⟩ := compact_bound j (isCompact_Icc.prod centered_compact) hc
  obtain ⟨D,hD,hS⟩ := homogeneous_bound (avg_K₀_scale χ) (avg_K₀_shell hχ) j
  refine ⟨B * 2^(2+j) + D, add_pos (mul_pos hB (pow_pos zero_lt_two _)) hD, ?_⟩
  intro s hs x hpos
  obtain ⟨y,hy,he⟩ := centered_rep x
  have hd : td x 0 = ‖y‖ := by
    change torusDist (proj x) _ = _
    rw [← he]
    exact hy
  have hsd := (show s + td x 0 ≤ 2 from
    (add_le_add hs.2 (td_le_one x 0)).trans_eq one_add_one_eq_two)
  rw [hd] at hpos hsd
  have hy0 : ContDiffAt ℝ ∞ (avg K₀ χ s) y := by
    rcases eq_or_lt_of_le hs.1 with he|ht
    · subst s
      rw [avg_zero hχ]
      exact smooth_K₀ (norm_pos_iff.mp (by rwa [zero_add] at hpos))
    exact (avg_smooth ht local_K₀ hχ).contDiffAt
  have hyR : ContDiffAt ℝ ∞ (avg (K - K₀) χ s) y :=
    (hc (s,y) ⟨hs,hy⟩).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hsum := avg_add hs.1 hrL local_K₀ hχ
  rw [sub_add_cancel] at hsum
  rw [← periodic_derivative (periodic_avg hp χ s) j _ _ he, hd,
    le_div_iff₀ (pow_pos hpos _), hsum, iteratedFDeriv_add_apply
      (contDiffAt_infty.mp hyR j) (contDiffAt_infty.mp hy0 j)]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hpos.le _)).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul (hR (s,y) ⟨hs,hy⟩)
    (pow_le_pow_left₀ hpos.le hsd _) (pow_nonneg hpos.le _) hB.le) (hS _ hs.1 _ hpos)

theorem kernelBounds_of_split (hp : Periodic3 K) (ho : ∀ z, K (-z) = -K z)
    (hK : ∀ z, proj z ≠ 0 → ContDiffAt ℝ ∞ K z)
    (hs : ∃ R : Field, ContDiffAt ℝ ∞ R 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : E), K z = K₀ z + R z) :
    KernelBounds K := by
  obtain ⟨χ,hχ⟩ := mollifier_exists
  intro j
  obtain ⟨C,hC,hb⟩ := bounds_of_regular hp (residual_smooth_zero ho hs) hK hχ j
  refine ⟨C,hC,fun z hz => ?_⟩
  obtain ⟨y,hy,he⟩ := centered_rep z
  have hn : y ≠ 0 := fun hu => hz (by rw [← he, hu, proj_zero])
  have hpos : 0 < (0 : ℝ) + td z 0 := by
    rw [zero_add, td, ← he, ← show td y 0 = torusDist (proj y) (proj 0) from rfl,
      show td y 0 = ‖y‖ from hy]
    exact norm_pos_iff.mpr hn
  simpa only [avg_zero hχ, zero_add] using hb 0 ⟨le_rfl, zero_le_one⟩ z hpos

end ColdSheet.Three.Kernel

namespace ColdSheet.Three
open Kernel

theorem softBounds {Γ K χ} (hg : IsGreen Γ K) (hχ : Mollifier χ) : SoftBounds K χ := by
  have hr := residual_smooth_zero (odd_kernel hg) hg.2.2.2.2.2.2.2.2.2.1
  have hK := fun z hz => smooth_off hg (x := z) hz
  constructor
  · intro s hs
    rw [avg_pos hs]
    exact avg_smooth hs (local_kernel hg.2.1 hr hK) hχ
  intro j
  obtain ⟨C,hC,hbound⟩ := bounds_of_regular hg.2.1 hr hK hχ j
  refine ⟨C,hC,fun s hs x => ?_⟩
  rw [avg_pos hs.1]
  exact hbound s ⟨hs.1.le,hs.2⟩ x (add_pos_of_pos_of_nonneg hs.1 (td_nonneg _ _))

end ColdSheet.Three
