/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! A Banach-valued derivative can be recovered through a separating
family of evaluations, once the candidate derivative is norm continuous. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Local

variable {V W H ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem lift_derivative {g : V → H} {D : V → V →L[ℝ] H}
    (e : ι → H →L[ℝ] W) (he : ∀ u v : H, (∀ i, e i u = e i v) → u = v)
    (hc : Continuous D) (hg : ∀ p i, HasFDerivAt (fun q => e i (g q)) ((e i).comp (D p)) p)
    (x : V) : HasFDerivAt g (D x) x := by
  have hid (h : V) : g (x+h) - g x = ∫ t in (0:ℝ)..1, D (x + t • h) h := by
    apply he
    intro i
    have hi : Continuous (fun t : ℝ => D (x+t • h) h) := by fun_prop
    rw [map_sub, ← (e i).intervalIntegral_comp_comm (hi.intervalIntegrable 0 1)]
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => e i (g (x+s • h))) (e i (D (x+t • h) h)) t := by
      have hu : HasDerivAt (fun s : ℝ => x+s • h) h t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const h).const_add x
      exact (hg _ i).comp_hasDerivAt t hu
    simpa only [one_smul,zero_smul,add_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (((e i).continuous.comp hi).intervalIntegrable 0 1)).symm
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) ε hε
  filter_upwards [ball_mem_nhds (0:V) hδ] with h hh
  have hi : Continuous (fun t : ℝ => D (x+t • h) h) := by fun_prop
  have hid' : g (x+h)-g x-D x h =
      ∫ t in (0:ℝ)..1, (D (x+t • h)-D x) h := by
    simp only [sub_apply]
    rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      sub_zero,one_smul,hid]
  rw [hid']
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε * ‖h‖) (fun t ht => ?_)).trans_eq (by simp)
  have ht' : t ∈ Icc (0:ℝ) 1 := by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
  apply ContinuousLinearMap.le_of_opNorm_le
  rw [← dist_eq_norm]
  apply le_of_lt
  apply hd
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht'.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans_lt (mem_ball_zero_iff.mp hh)

end ColdSheet.Three.Local
