/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Annuli
import ColdSheet.Three.Limit.Compactness
import ColdSheet.Three.Geometry.Distance

/-! # Persistence of space-time counts under uniform convergence -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Limit
variable {D T : ℝ} {Z : ℕ → Sheet} {X : Sheet}

theorem count_limit (hD : 0 ≤ D) (hz : Converges Z X T)
    (hc : ∀ n, BallCount (Z n) (Icc 0 T) D) : BallCount X (Icc 0 T) (8*D) := by
  intro q j
  have ht : ∀ᵐ z ∂labelsTime T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  cases j with
  | zero =>
    have h := hc 0 q 0
    simp only [scale,pow_zero,td_le_one,setOf_true,Nat.cast_zero,zero_add,one_pow,mul_one] at h ⊢
    exact h.trans (by linarith)
  | succ j =>
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hz.1 _
      (half_pos (scale_pos (j+1)))).exists
    refine le_trans ?_ ((hc n q j).trans ?_)
    · apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [ht] with z hs h
      change td ((Z n).x z.1 q) ((Z n).x z.1 z.2) ≤ scale j
      change td (X.x z.1 q) (X.x z.1 z.2) ≤ scale (j+1) at h
      have hp (p : E) : td (X.x z.1 p) ((Z n).x z.1 p) ≤ scale (j+1)/2 := by
        refine (td_le_norm_sub _ _).trans ?_
        rw [← dist_eq_norm]
        exact (hn (z.1,p) ⟨hs,mem_univ _⟩).le
      have ha := Geometry.td_triangle ((Z n).x z.1 q) (X.x z.1 q) ((Z n).x z.1 z.2)
      rw [Geometry.td_comm ((Z n).x z.1 q) (X.x z.1 q)] at ha
      have hb := Geometry.td_triangle (X.x z.1 q) (X.x z.1 z.2) ((Z n).x z.1 z.2)
      linarith only [hp q,hp z.2,h,ha,hb,scale_succ j]
    · rw [scale_succ,Nat.cast_add,Nat.cast_one]
      have hpos := mul_nonneg hD (pow_nonneg (scale_pos j).le 3)
      linarith only [hpos]

/-- The limiting observation avoids the pole in time times labels.
No density or differentiability assumption is used here. -/
theorem off_diagonal_count (hc : BallCount X (Icc 0 T) D) (q : E) :
    ∀ᵐ z ∂labelsTime T, proj (X.x z.1 q - X.x z.1 z.2) ≠ 0 := by
  let S := {z : ℝ × E | ¬proj (X.x z.1 q - X.x z.1 z.2) ≠ 0}
  have hb (n : ℕ) : (labelsTime T).real S ≤ D * ((n:ℝ)+1) * scale n ^ 3 := by
    refine (measureReal_mono ?_).trans (hc q n)
    intro z hz
    have he : proj (X.x z.1 q - X.x z.1 z.2) = 0 := not_not.mp hz
    rw [proj_sub,sub_eq_zero] at he
    exact ((Geometry.td_zero_iff _ _).mpr he).le.trans (scale_pos n).le
  have hx : (0:ℝ) ≤ (2⁻¹:ℝ)^3 := by norm_num
  have hy : (2⁻¹:ℝ)^3 < 1 := by norm_num
  have ht := ((tendsto_self_mul_const_pow_of_lt_one hx hy).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hx hy)).const_mul D
  have hn : (labelsTime T).real S ≤ 0 := by
    simp only [add_zero,mul_zero] at ht
    apply ge_of_tendsto' ht
    intro n
    have h := hb n
    rw [scale,pow_right_comm] at h
    exact h.trans_eq (by ring)
  rw [ae_iff]
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hn measureReal_nonneg) |>.resolve_right
    (measure_ne_top _ _)

end ColdSheet.Three.Limit
