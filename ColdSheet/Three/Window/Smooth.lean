/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.BootstrapSmooth
import ColdSheet.Three.Early.Velocity
import ColdSheet.Three.Window

/-! # Compact smooth bounds for the continuation argument
These constants may depend on the softening. They enter only the
length of the continuation step for this particular trajectory. -/
noncomputable section
open Set Filter Metric Function
open scoped ContDiff Topology
namespace ColdSheet.Three.Bootstrap
open Geometry
variable {K : Field} {X : Sheet} {T τ : ℝ}

open Early

lemma regular {φ} (hT : 0 < T) (h : SmoothSheet K φ X (Icc 0 T)) :
    Regularity X (Icc 0 T) := by
  obtain ⟨M,hm,hv⟩ := closed_periodic_bound h.2.2.2.1 (fun t ht => (h.2.1 t ht).2.1)
  exact Limit.regularity_of_smooth hT h hm hv

lemma acc_periodic {φ} (hT : 0 < T) (h : SmoothSheet K φ X (Icc 0 T)) (t) (ht : t ∈ Icc 0 T) :
    Periodic3 (F K (X.x t)) := by
  intro p q he
  have hp := (h.2.2.2.2 t ht p).2
  have hq := (h.2.2.2.2 t ht q).2
  have hp' : HasDerivWithinAt (fun u => X.v u q) (F K (X.x t) p) (Icc 0 T) t :=
    hp.congr_of_mem (fun u hu => (h.2.1 u hu).2.1 q p he.symm) ht
  have hu := uniqueDiffOn_Icc hT t ht
  exact (hp'.derivWithin hu).symm.trans (hq.derivWithin hu)

lemma increments {φ} (hT : 0 < T) (h : SmoothSheet K φ X (Icc 0 T)) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ p q,
      ‖X.x t p - X.x r p‖ ≤ M * |t-r| ∧
      ‖A X t p - A X r q‖ ≤ M * (|t-r| + td p q) ∧
      ‖DV X t p - DV X r p‖ ≤ M * |t-r| ∧
      ‖F K (X.x t) p - F K (X.x r) p‖ ≤ M * |t-r| := by
  obtain ⟨B,hB,hx⟩ := closed_periodic_bound (f := fun t q => X.x t q - q)
    (h.2.2.1.sub contDiffOn_snd) (fun t ht => (h.2.1 t ht).1)
  obtain ⟨C,hC,ha⟩ := closed_periodic_bound (f := A X) (closed_label hT h.2.2.1)
    (fun t ht => lift_deriv (h.2.1 t ht).1)
  obtain ⟨D,hD,hd⟩ := closed_periodic_bound (f := DV X) (closed_label hT h.2.2.2.1)
    (fun t ht => periodic_deriv (h.2.1 t ht).2.1)
  obtain ⟨G,hG,hg⟩ := closed_periodic_bound (f := fun t => F K (X.x t))
    (closed_force hT h) (acc_periodic hT h)
  refine ⟨B+C+D+G+1,by positivity,fun t ht r hr p q => ?_⟩
  have ht' := abs_nonneg (t-r)
  refine ⟨?_,(ha t ht r hr p q).trans (mul_le_mul_of_nonneg_right (by linarith)
    (add_nonneg ht' (td_nonneg _ _))),?_,?_⟩
  · simpa only [sub_sub_sub_cancel_right,td_self,add_zero] using
      (hx t ht r hr p p).trans (mul_le_mul_of_nonneg_right
        (show B ≤ B+C+D+G+1 by linarith) (add_nonneg ht' (td_nonneg p p)))
  · simpa only [td_self,add_zero] using (hd t ht r hr p p).trans (mul_le_mul_of_nonneg_right
      (show D ≤ B+C+D+G+1 by linarith) (add_nonneg ht' (td_nonneg p p)))
  · simpa only [td_self,add_zero] using (hg t ht r hr p p).trans (mul_le_mul_of_nonneg_right
      (show G ≤ B+C+D+G+1 by linarith) (add_nonneg ht' (td_nonneg p p)))

end ColdSheet.Three.Bootstrap
