/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.BallCount
import ColdSheet.Three.Geometry.LinearBasic
import ColdSheet.Three.Geometry.SoftTensor

/-! # Contact mass for one label annulus -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Kernel

variable {w : Window} {X Y : Sheet} {Γ φ χ : Potential} {K : Field} {t τ ε r : ℝ}

def sourceBall (I : Set ℝ) (q : E) (ε : ℝ) := {z : ℝ × E | z.1 ∈ I ∧ td z.2 q ≤ ε}

lemma tight_count {δ H : ℝ}
    (hdiam : ∀ (I : Set ℝ) (S : Set (ℝ × E)) (R T : ℝ), 0 < R → 0 < T →
      (∀ x ∈ S, ∀ y ∈ S, td x.2 y.2 ≤ R ∧ |x.1-y.1| ≤ T) →
      ((volume.restrict I).prod dq).real S ≤ H * T * R^3)
    (hδ : 0 < δ) (hε : 0 < ε) (hy : MapClass X Y w t) (hlen : w.h ≤ 1)
    (q : E) : (winMeasure w t).real (sourceBall (w.interval t) q (ε/δ)) ≤
      H * (2/δ)^3 * ε^3 := by
  refine (hdiam _ _ (2*(ε/δ)) 1 (by positivity) one_pos ?_).trans_eq ?_
  · intro x hx y hy'
    refine ⟨(td_triangle _ q _).trans ?_,short_time hy hlen _ hx.1 _ hy'.1⟩
    rw [td_comm q,two_mul]
    exact add_le_add hx.2 hy'.2
  · ring

theorem source_count (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ →
      w.h ≤ 1 → MapClass X Y w t → ∀ ε : ℝ, 0 < ε → ∀ q : E,
        (winMeasure w t).real (sourceBall (w.interval t) q ε) ≤ C*ε^3 ∧
        ∀ r ∈ Ioc (0:ℝ) 1, (winMeasure w t).real (shell Y (w.interval t) q ε r) ≤ C*ε^3 := by
  obtain ⟨δ,D,hδ,hδ1,hD,hann⟩ := annulus_count hτ hc hi
  obtain ⟨H,hH,hdiam⟩ := diameter_volume
  let C := max (H*(2/δ)^3) D
  refine ⟨δ,C,hδ,lt_max_of_lt_right hD,?_⟩
  intro w Y t hw hη hsm hlen hy ε hε q
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  have ht := (tight_count hdiam hδ hε hy hlen q).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ D) (pow_nonneg hε.le 3))
  refine ⟨(measureReal_mono (fun z hz => show z ∈ sourceBall (w.interval t) q (ε/δ)
    from ⟨hz.1,hz.2.trans (le_div_self hε.le hδ hδ1)⟩)).trans ht,?_⟩
  intro r hr
  by_cases h : ε ≤ δ*r
  · let p := rep (proj q)
    have hs : shell Y (w.interval t) q ε r ⊆ shell Y (w.interval t) p ε r := by
      intro z hz
      have he : proj p = proj q := proj_rep _
      have hp := lift_td_eq (hy.2.1.1 z.1 hz.1.1).1 he
      unfold shell nearby td at *
      simpa only [mem_setOf_eq,hp,he] using hz
    exact (measureReal_mono hs).trans ((hann w Y t hw hη hsm hy p (rep_mem _) r hr ε ⟨hε,h⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hε.le _)))
  · have hs : shell Y (w.interval t) q ε r ⊆ sourceBall (w.interval t) q (ε/δ) := by
      intro z hz
      refine ⟨hz.1.1,hz.2.2.trans ?_⟩
      rw [le_div_iff₀ hδ,mul_comm]
      exact (not_le.mp h).le
    exact (measureReal_mono hs).trans ht

lemma bump_bound (hχ : Mollifier χ) : ∃ C : ℝ, 0 < C ∧ ∀ ε, 0 < ε → ∀ x y : E,
    |bump χ ε (x-y)| ≤ C/ε^3 ∧ (bump χ ε (x-y) ≠ 0 → td y x ≤ ε) := by
  obtain ⟨R,hR⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    hχ.1.continuous.continuousOn
  have hbound (u : E) : |χ u| ≤ max 1 R := by
    by_cases h : ‖u‖ ≤ 1
    · rw [← Real.norm_eq_abs]
      exact (hR _ (mem_closedBall_zero_iff.mpr h)).trans (le_max_right _ _)
    rw [hχ.2.2.2.1 u (not_le.mp h),abs_zero]
    exact le_max_of_le_left zero_le_one
  refine ⟨max 1 R,lt_max_of_lt_left one_pos,?_⟩
  intro ε hε x y
  let z := center (proj (x-y))
  change |(ε^3)⁻¹ * χ (ε⁻¹ • z)| ≤ _ ∧ ((ε^3)⁻¹ * χ (ε⁻¹ • z) ≠ 0 → _)
  constructor
  · rw [abs_mul,abs_of_pos (by positivity : 0 < (ε^3)⁻¹),div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound _) (by positivity)
  · intro h
    by_contra! h'
    have hl : 1 < ‖ε⁻¹ • z‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),one_lt_inv_mul₀ hε]
      unfold z
      rwa [center_norm,← norm_wrap,sub_zero,norm_wrap,td_comm]
    exact h (by rw [hχ.2.2.2.1 _ hl,mul_zero])

end ColdSheet.Three.Geometry
