/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Contact

/-! # Smallness of a graded profile on short time windows -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {X Y : Sheet} {w : Window} {t β ρ ε d R S B : ℝ}

lemma win_mass_le (hy : MapClass X Y w t) :
    (winMeasure w t).real univ ≤ w.h := by
  rw [winMeasure,← univ_prod_univ,measureReal_prod_prod]
  simp only [probReal_univ,mul_one,measureReal_restrict_apply_univ,Window.interval,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hy.1.1)]
  have h := hy.1.2
  unfold Window.start
  linarith only [h]

lemma graded_one {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (β : ℝ) :
    graded β 1 r = r^β / r^3 := by
  rw [graded,div_one,min_eq_left (hr.2.trans ((one_le_div hr.1).mpr hr.2))]

lemma graded_cut {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (hb : 0 < β) (hρ : 0 < ρ) :
    graded (β+β) 1 r ≤ ρ^β * graded β 1 r + 1/ρ^3 := by
  rw [graded_one hr,graded_one hr]
  have hp := hr.1
  rcases le_total r ρ with h|h
  · rw [Real.rpow_add hp,← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hp.le h hb.le) (by positivity)) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (div_le_div₀ zero_le_one (Real.rpow_le_one hp.le hr.2 (add_nonneg hb.le hb.le))
      (pow_pos hρ 3) (pow_le_pow_left₀ hρ.le h 3)).trans (le_add_of_nonneg_left (by positivity))

lemma graded_short (hy : MapClass X Y w t) (hb : 0 < β) (hρ : 0 < ρ)
    (hh : w.h ≤ ρ^4) (hε : ε ∈ Ioc (0:ℝ) 1) (p : E)
    (h₁ : Integrable (fun z => graded β 1 (radii Y ε p p z)) (winMeasure w t))
    (h₂ : Integrable (fun z => graded (β+β) 1 (radii Y ε p p z)) (winMeasure w t))
    (hcost : (∫ z, graded β 1 (radii Y ε p p z) ∂winMeasure w t) ≤ B) :
    (∫ z, graded (β+β) 1 (radii Y ε p p z) ∂winMeasure w t) ≤ ρ^β * B + ρ := by
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  have hr (z : ℝ × E) : radii Y ε p p z ∈ Ioc (0:ℝ) 1 :=
    ⟨hε.1.trans_le (radius_bounds hε _ _ _ _).1,(radius_bounds hε _ _ _ _).2⟩
  refine (integral_mono h₂ ((h₁.const_mul (ρ^β)).add (integrable_const (1/ρ^3)))
    (fun z => graded_cut (hr z) hb hρ)).trans ?_
  change (∫ z, ρ^β * graded β 1 (radii Y ε p p z) + 1/ρ^3 ∂winMeasure w t) ≤ _
  rw [integral_add (h₁.const_mul _) (integrable_const _),integral_const,integral_const_mul,smul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hcost (by positivity)) ?_
  exact (mul_le_mul_of_nonneg_right ((win_mass_le hy).trans hh)
    (by positivity : 0 ≤ 1/ρ^3)).trans_eq (by field_simp)

lemma nested_bound {v a : ℝ → E → E} {g h : ℝ × E → ℝ}
    (hy : MapClass X Y w t) (hB : 0 ≤ B)
    (h₁ : Integrable g (winMeasure w t)) (h₂ : Integrable h (winMeasure w t))
    (h₃ : ∀ s ∈ w.interval t, Integrable (v s) dq ∧ Integrable (a s) dq ∧
       ‖∫ u, a s u ∂dq‖ ≤ R * (∫ u, g (s,u) ∂dq) ∧
       ∀ u, ‖v s u-a s u‖ ≤ B + S * h (s,u)) :
    ‖∫ s in w.interval t, ∫ u, v s u ∂dq‖ ≤
      R * (∫ z, g z ∂winMeasure w t) + B*w.h + S * (∫ z, h z ∂winMeasure w t) := by
  let μ := volume.restrict (w.interval t)
  haveI : IsFiniteMeasure μ := by unfold μ Window.interval; infer_instance
  have hi := h₁.integral_prod_left.const_mul R
  have hj := h₂.integral_prod_left.const_mul S
  have hc := integrable_const (μ := μ) B
  refine (norm_integral_le_of_norm_le ((hi.add hc).add hj) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet (w.interval t) from measurableSet_Icc),
      h₂.prod_right_ae] with s hs hs'
    obtain ⟨hvi,hai,ha,hv⟩ := h₃ s hs
    have hsub : ‖(∫ u, v s u ∂dq) - ∫ u, a s u ∂dq‖ ≤ B + S * ∫ u, h (s,u) ∂dq := by
      rw [← integral_sub hvi hai]
      refine (norm_integral_le_of_norm_le
        ((integrable_const B).add (hs'.const_mul S)) (Eventually.of_forall (hv ·))).trans_eq ?_
      simp only [Pi.add_apply,integral_add (integrable_const B) (hs'.const_mul S),
        integral_const,probReal_univ,one_smul,integral_const_mul]
    refine (norm_le_norm_sub_add _ (∫ u, a s u ∂dq)).trans ?_
    exact (add_le_add hsub ha).trans_eq (by simp only [Pi.add_apply]; ring)
  · simp only [Pi.add_apply]
    rw [integral_add (f := fun s => R*(∫ u, g (s,u) ∂dq)+B) (hi.add hc) hj,
      integral_add hi hc,integral_const_mul,integral_const_mul,integral_const,smul_eq_mul]
    rw [winMeasure,integral_prod _ h₁,integral_prod _ h₂]
    have hmass : μ.real univ ≤ w.h := by
      simpa only [winMeasure,← univ_prod_univ,measureReal_prod_prod,probReal_univ,mul_one] using
        win_mass_le hy
    exact add_le_add_left (add_le_add_right ((mul_le_mul_of_nonneg_right hmass hB).trans_eq
      (mul_comm _ _)) _) _

end ColdSheet.Three.Geometry
