/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Distance
import ColdSheet.Three.Geometry.Velocity

/-! # Uniform bounds on the derivative kernel away from the singular scale -/
noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ : Potential} {r ε C : ℝ}

lemma softened_periodic (hK : Periodic3 K) (χ : Potential) (ε : ℝ) :
    Periodic3 (softened K χ ε) := by
  by_cases he : ε = 0
  · simpa [softened,he] using hK
  intro x y hxy
  simp only [softened,if_neg he]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z =>
    congrArg (χ z • ·) (hK _ _ (by rw [proj_sub,proj_sub,hxy])))

lemma scale_bounds (hK : Periodic3 K) (hs : SoftBounds K χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0:ℝ) 1,
      let D := fderiv ℝ (softened K χ ε)
      Differentiable ℝ D ∧ Periodic3 D ∧ ∀ x r, 0 < r → r ≤ ε + td x 0 →
        ‖D x‖ ≤ C / r^3 ∧ ‖fderiv ℝ D x‖ ≤ C / r^4 := by
  obtain ⟨C₁,h₁,hfirst⟩ := hs.2 1
  obtain ⟨C₂,h₂,hsecond⟩ := hs.2 2
  refine ⟨C₁+C₂,add_pos h₁ h₂,fun ε he => ?_⟩
  have hd : ContDiff ℝ 1 (fderiv ℝ (softened K χ ε)) :=
    (contDiff_infty_iff_fderiv.mp (hs.1 ε he.1)).2.of_le (by simp)
  refine ⟨hd.differentiable one_ne_zero,periodic_deriv (softened_periodic hK χ ε),
    fun x r hr hle => ⟨?_, ?_⟩⟩
  · have hx := hfirst ε he x
    rw [norm_iteratedFDeriv_one] at hx
    exact hx.trans (div_le_div₀ (add_pos h₁ h₂).le (le_add_of_nonneg_right h₂.le)
      (pow_pos hr 3) (pow_le_pow_left₀ hr.le hle 3))
  · have hx := hsecond ε he x
    rw [show (2:ℕ) = 1+1 by rfl, ← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hx
    exact hx.trans (div_le_div₀ (add_pos h₁ h₂).le (le_add_of_nonneg_left h₁.le)
      (pow_pos hr 4) (pow_le_pow_left₀ hr.le hle 4))

def ScaleBounds (D : E → Mat) (ε C : ℝ) : Prop :=
  ∀ x r, 0 < r → r ≤ ε + td x 0 → ‖D x‖ ≤ C / r^3 ∧ ‖fderiv ℝ D x‖ ≤ C / r^4

lemma soft_global {D : E → Mat} (hd : Differentiable ℝ D)
    (hb : ScaleBounds D ε C) (hC : 0 < C) (he : ε ∈ Ioc (0 : ℝ) 1) :
    (∀ x, ‖D x‖ ≤ C / ε^4) ∧ ∀ x y, ‖D x - D y‖ ≤ C / ε^4 * ‖x-y‖ := by
  have hbound (x) := hb x ε he.1 (le_add_of_nonneg_right (td_nonneg x 0))
  refine ⟨fun x => (hbound x).1.trans ?_,fun x y => ?_⟩
  · exact div_le_div_of_nonneg_left hC.le (pow_pos he.1 4)
      (pow_le_pow_of_le_one he.1.le he.2 (by decide))
  · exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => (hbound z).2) (mem_univ y) (mem_univ x)

end ColdSheet.Three.Geometry
