/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Budget
import ColdSheet.Three.Trajectories
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The reference acceleration along each label -/
noncomputable section
open MeasureTheory Filter Set Function
namespace ColdSheet.Three.Weak

variable {K : Field} {Γ : Potential} {X : Sheet} {T a t : ℝ}

theorem force_integrable (hr : Regularity X (Icc 0 T)) (he : SheetEq K X (Icc 0 T))
    (q : E) : IntegrableOn (fun s => F K (X.x s) q) (Icc 0 T) := by
  obtain ⟨V,hV⟩ := velocity_lip_time hr.2.2.2
  let v := fun t => X.v t q
  have hi : IntegrableOn (deriv v) (Icc 0 T) := by
    refine Integrable.of_bound (measurable_deriv v).aestronglyMeasurable (V:ℝ) ?_
    filter_upwards [ae_interior 0 T] with s hs
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2) (hV q)
  exact hi.congr ((he q).mono fun _ h => h.2.deriv)

theorem reference_increment (hr : Regularity X (Icc 0 T)) (he : SheetEq K X (Icc 0 T))
    (q : E) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) :
    (∫ s in Icc a t, F K (X.x s) q) = X.v t q - X.v a q := by
  have hsub := Icc_subset_Icc ha ht
  have hint := (force_integrable hr he q).mono_set hsub
  obtain ⟨V,hV⟩ := velocity_lip_time hr.2.2.2
  ext i
  let R : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change R (∫ s in Icc a t, F K (X.x s) q) = R (X.v t q - X.v a q)
  rw [← R.integral_comp_comm hint,map_sub]
  have hL := R.lipschitz.comp_lipschitzOnWith ((hV q).mono hsub)
  rw [← uIcc_of_le hat] at hL
  have h := hL.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hat,restrict_Ioc_eq_restrict_Icc] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (he q)] with s hs
  exact (R.hasFDerivAt.comp_hasDerivAt s hs.2).deriv.symm

def refPair (X : Sheet) (T s : ℝ) (γ η : Trajectory) :=
  refPos X T s γ - refPos X T s η

def offset (X : Sheet) (T s : ℝ) (γ : Trajectory) := pos γ s - refPos X T s γ

def rivalPair (s : ℝ) (γ η : Trajectory) := pos γ s - pos η s

theorem rivalPair_eq (X : Sheet) (T s : ℝ) (γ η : Trajectory) :
    rivalPair s γ η = refPair X T s γ η + (offset X T s γ - offset X T s η) := by
  unfold rivalPair refPair offset
  abel

theorem rival_distance (s : ℝ) (γ η : Trajectory) :
    td (rivalPair s γ η) 0 = torusDist (phase s γ).1 (phase s η).1 := by
  rw [rivalPair,Limit.td_sub,td,proj_pos,proj_pos]

theorem ref_integral {μ : Measure Trajectory} (hl : μ.map label = dq)
    (hr : Regularity X (Icc 0 T)) (hk : Measurable K)
    {s : ℝ} (hs : s ∈ Icc 0 T) (γ : Trajectory) :
    (∫ η, K (refPair X T s γ η) ∂μ) = F K (X.x s) (label γ) := by
  unfold refPair refPos
  rw [clamp_eq hs,F,← hl]
  exact (integral_map (f := fun y => K (X.x s (label γ) - X.x s y))
    measurable_label.aemeasurable
    (hk.comp (measurable_const.sub (hr.2.1 s hs).continuous.measurable)).aestronglyMeasurable).symm

theorem ref_integrable {μ : Measure Trajectory} (hl : μ.map label = dq)
    (hr : Regularity X (Icc 0 T)) (hk : Measurable K)
    {s : ℝ} (hs : s ∈ Icc 0 T) (γ : Trajectory) (hi : Absolute K (X.x s) (label γ)) :
    Integrable (fun η => K (refPair X T s γ η)) μ := by
  unfold refPair refPos
  rw [clamp_eq hs]
  rw [Absolute,← hl] at hi
  exact (integrable_map_measure
    (hk.comp (measurable_const.sub (hr.2.1 s hs).continuous.measurable)).aestronglyMeasurable
    measurable_label.aemeasurable).mp hi

end ColdSheet.Three.Weak
