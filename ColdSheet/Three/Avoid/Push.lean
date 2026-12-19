/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Avoid.Cone
import ColdSheet.Three.Avoid.Compact

/-! Push the trial law down to continuous paths without taking a sequence
of measures on path space. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace ColdSheet.Three.Weak.SP

variable {T : ℝ} {hT : 0 < T} {μ : Measure Z} {b : Z → Ambient}
  {π : Measure (Trial T)}

def PathBound (hT : 0 < T) (μ : Measure Z) (b : Z → Ambient) (ρ : Measure (ATPath T)) :=
  ∀ L : Cost, Nice L → ∀ G : ATPath T → ℝ,
    Continuous G → (∃ C, ∀ γ, ‖G γ‖ ≤ C) →
    (∀ γ u, Driven hT γ u → G γ ≤ Action hT L γ u) →
      (∫ γ, G γ ∂ρ) ≤ ∫ z, L z (b z) ∂μ

theorem LawBound.push (h : LawBound hT μ b π)
    (hc : ∀ᵐ U : Trial T ∂π, Cauchy (U : Filter (ATPath T))) :
    PathBound hT μ b (π.map collapse) := by
  rintro L hL G hG ⟨M,hM⟩ hadd
  let H : ATPath T → Icc (-M) M := fun γ =>
    ⟨G γ,abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (hM γ))⟩
  have hh : Continuous H := hG.subtype_mk _
  let F : C(Trial T,ℝ) := ⟨fun U => (Ultrafilter.extend H U).val,
    continuous_subtype_val.comp (continuous_ultrafilter_extend H)⟩
  have he : (fun U => G (collapse U)) =ᵐ[π] F := by
    filter_upwards [hc] with U hU
    have h₁ : Ultrafilter.extend H U = H (collapse U) := by
      rw [ultrafilter_extend_eq_iff,U.coe_map]
      exact (hh.tendsto _).mono_left hU.le_nhds_lim
    exact (congrArg Subtype.val h₁).symm
  rw [integral_map (collapse_measurable hc) hG.aestronglyMeasurable,integral_congr_ae he]
  apply h L hL
  intro γ u hγ
  change (Ultrafilter.extend H (pure γ)).val ≤ _
  rw [ultrafilter_extend_pure]
  exact hadd _ _ hγ

end ColdSheet.Three.Weak.SP
