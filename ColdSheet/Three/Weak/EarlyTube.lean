/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Sections
import ColdSheet.Three.Weak.Tube
import ColdSheet.Three.Early.HolderData

/-! # Tube volume before crossing, and joining two windows -/
noncomputable section
open MeasureTheory Set Filter
namespace ColdSheet.Three.Weak
open Geometry

variable {K : Field} {φ : Potential} {X : Sheet} {P : ℝ → E} {τ S T a t b : ℝ}

theorem early_tube (hc : Classical K φ X (Ico 0 τ)) (hS : S < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ → E, Continuous P → ∀ J : Set ℝ, ∀ b : ℝ, 0 < b →
      (windowVol 0 S).real (tube X P (J ∩ Icc 0 S) b) ≤ C*b^3 := by
  obtain ⟨M,k,_,hk,hl⟩ := Early.compact_classical hc hS
  have hk' := hk.1
  have hr := (Sheet.regular_before hc.1 hS).2.1
  refine ⟨(2/k)^3*(2*(|S|+1)),by positivity,?_⟩
  intro P hP J b hb
  let U := tube X P (Icc 0 S) b
  have hm : MeasurableSet U := (closed_tube isClosed_Icc (regularity_continuousOn_x hr) hP b).measurableSet
  have hs : tube X P (J ∩ Icc 0 S) b ⊆ U := fun _ h => ⟨h.1.2,h.2⟩
  have ht (z) (hz : z ∈ U) : |z.1-0| ≤ |S|+1 := by
    rw [sub_zero,abs_of_nonneg hz.1.1]
    exact hz.1.2.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hsec (s : ℝ) : dq.real (Prod.mk s ⁻¹' U) ≤ (2*(b/k))^3 := by
    refine spatial_diameter (div_pos hb hk') ?_
    intro p hp q hq
    have h := (hl s hp.1).2 p q
    have hh := (td_triangle (X.x s p) (P s) (X.x s q)).trans
      (add_le_add ((td_comm _ _).le.trans hp.2) hq.2)
    rw [le_div_iff₀ hk']
    linarith only [h,hh]
  refine (measureReal_mono hs).trans ((by_sections _ hm (by positivity) (by positivity) 0 ht hsec).trans_eq ?_)
  ring

lemma restrict_tube (a t b : ℝ) (J : Set ℝ) (X : Sheet) (P : ℝ → E) :
    (windowVol a t).real (tube X P J b) =
      (windowVol a t).real (tube X P (J ∩ Icc a t) b) := by
  apply measureReal_congr
  have h : ∀ᵐ z ∂windowVol a t, z.1 ∈ Icc a t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h] with z hz
  change (z.1 ∈ J ∧ _) = ((z.1 ∈ J ∧ z.1 ∈ Icc a t) ∧ _)
  rw [and_iff_left hz]

theorem split_tube (ha : 0 ≤ a) (ht : t ≤ T) (S : ℝ) :
    (windowVol a t).real (tube X P (Icc a t) b) ≤
      (windowVol 0 S).real (tube X P (Icc a t ∩ Icc 0 S) b) +
      (windowVol S T).real (tube X P (Icc a t ∩ Icc S T) b) := by
  have hsub : Icc a t ⊆ Icc 0 S ∪ Icc S T := by
    intro s hs
    exact (le_total s S).imp (fun h => ⟨ha.trans hs.1,h⟩) (fun h => ⟨h,hs.2.trans ht⟩)
  have ht' : volume.restrict (Icc a t) ≤ volume.restrict (Icc 0 S) + volume.restrict (Icc S T) :=
    (Measure.restrict_mono hsub le_rfl).trans (Measure.restrict_union_le _ _)
  have hp := Measure.prod_mono ht' (le_refl dq)
  rw [Measure.add_prod] at hp
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) (hp (tube X P (Icc a t) b))
  rw [← measureReal_def,← measureReal_def,measureReal_add_apply] at hh
  rw [← restrict_tube,← restrict_tube]
  exact hh

end ColdSheet.Three.Weak
