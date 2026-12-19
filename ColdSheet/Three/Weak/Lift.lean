/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Euclidean
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Recovering lifted positions from ambient velocities -/
noncomputable section
open MeasureTheory Set Function Filter
namespace ColdSheet.Three.Weak

variable {T : ℝ} {K : Field} {g : Curve}

theorem primitive_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F} (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

def start (hT : 0 < T) (η : ATPath T) : E :=
  rep (decode (read hT η 0).1)

def position (hT : 0 < T) (η : ATPath T) (t : ℝ) : E :=
  start hT η + ∫ s in (0:ℝ)..t, (read hT η s).2

@[simp] theorem position_zero (hT : 0 < T) (η : ATPath T) :
    position hT η 0 = start hT η := by
  rw [position, intervalIntegral.integral_same, add_zero]

theorem position_deriv (hT : 0 < T) (η : ATPath T) (t : ℝ) :
    HasDerivAt (position hT η) (read hT η t).2 t :=
  (primitive_deriv (continuous_read hT η).snd t).const_add _

def liftPath (hT : 0 < T) (η : ATPath T) : Trajectory :=
  ⟨fun t => (position hT η t, (read hT η t).2),
    (continuous_iff_continuousAt.mpr fun t => (position_deriv hT η t).continuousAt).prodMk
      (continuous_read hT η).snd⟩

theorem measurable_liftPath (hT : 0 < T) : Measurable (liftPath hT) := by
  have h0 : Measurable (start hT) :=
    measurable_rep.comp (measurable_decode.comp (measurable_read hT 0).fst)
  have hm : Measurable (uncurry (fun (t : ℝ) (η : ATPath T) => (read hT η t).2)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun η => (continuous_read hT η).snd) (fun t => (measurable_read hT t).snd)
  have hi (s : Set ℝ) : Measurable (fun η => ∫ t in s, (read hT η t).2) :=
    (hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict s)).measurable
  have hp (t : ℝ) : Measurable (fun η => position hT η t) :=
    h0.add ((hi (Ioc 0 t)).sub (hi (Ioc t 0)))
  exact (measurable_pi_lambda _ fun t => (hp t).prodMk (measurable_read hT t).snd).subtype_mk

variable {hT : 0 < T} {η : ATPath T}

theorem spin_deriv (h : Solves hT (drift K g T) η) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => (read hT η s).1)
      (spin (read hT η t).1 (read hT η t).2) (Icc 0 T) t := by
  have hd := (primitive_deriv (continuous_spin.comp (continuous_read hT η)) t).const_add
    (read hT η 0).1
  refine hd.hasDerivWithinAt.congr_of_mem ?_ ht
  intro u hu
  have hi := h.1.mono_set (Icc_subset_Icc (le_refl (0:ℝ)) hu.2)
  have he := congrArg Prod.fst (h.2 u hu)
  rw [Prod.fst_add, fst_integral hi] at he
  rw [intervalIntegral.integral_of_le hu.1, ← integral_Icc_eq_integral_Ioc]
  exact he

/-- The derivative of the integrating factor product vanishes identically. -/
theorem unique_angle {z a : ℝ → ℂ} {w : ℝ → ℂ}
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (z t * w t) (Icc 0 T) t)
    (ha : ∀ t, HasDerivAt a (w t) t) (h0 : z 0 = Complex.exp (a 0)) :
    ∀ t ∈ Icc 0 T, z t = Complex.exp (a t) := by
  let p := fun t => z t * Complex.exp (-a t)
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt p 0 (Icc 0 T) t := by
    intro t ht
    have h := (hz t ht).mul (ha t).neg.cexp.hasDerivWithinAt
    have he : z t * w t * Complex.exp (-a t) + z t * (Complex.exp (-a t) * -w t) = 0 := by ring
    rw [Pi.neg_apply, he] at h
    exact h
  have hp : p 0 = 1 := by
    unfold p
    rw [h0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  intro t ht
  have h := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℂ)) hd (C := 0) (fun _ _ => (norm_zero).le)
    ⟨le_rfl,ht.1.trans ht.2⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hp] at h
  unfold p at h
  rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h
  exact h

theorem angles_eq (h : Solves hT (drift K g T) η)
    (h0 : embed (decode (read hT η 0).1) = (read hT η 0).1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (read hT η t).1 = embed (proj (position hT η t)) := by
  funext i
  rw [embed_proj]
  refine unique_angle (z := fun s => (read hT η s).1 i)
    (w := fun s => omega i (read hT η s).2) (a := fun s => omega i (position hT η s))
    (fun s hs => hasDerivWithinAt_pi.mp (spin_deriv h hs) i)
    (fun s => (omega i).hasFDerivAt.comp_hasDerivAt s (position_deriv hT η s)) ?_ t ht
  rw [← embed_proj, position_zero, start, proj_rep, h0]

end ColdSheet.Three.Weak
