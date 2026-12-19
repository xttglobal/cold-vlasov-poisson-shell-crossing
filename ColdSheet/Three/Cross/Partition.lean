/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Cutoff
import ColdSheet.Three.Cross.DirectResult
import ColdSheet.Three.Edge.SmallShift

noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {X Y : Sheet} {K : Field} {χ φ : Potential} {w : Window}
  {t ε b B B' τ : ℝ} {f : ℝ → ℝ} {U : ℝ → Field}

lemma complement_bound {μ : Measure (ℝ × E)} {g : ℝ × E → E}
    (hg : Integrable g μ) (p : E) {R : ℝ} (_hR : 0 < R) :
    ‖∫ z, g z ∂μ‖ ≤ ‖∫ z, contactCut p R z.2 • g z ∂μ‖ +
      ‖∫ z, (1 - contactCut p R z.2) • g z ∂μ‖ := by
  have hi : Integrable (fun z => contactCut p R z.2 • g z) μ := by
    refine hg.bdd_smul 1 ((contactCut_cont p R).comp continuous_snd).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (contactCut_range _ _ _).1]
    exact (contactCut_range _ _ _).2
  simp_rw [sub_smul,one_smul]
  rw [integral_sub hg hi]
  simpa only [add_sub_cancel] using norm_add_le (∫ z, contactCut p R z.2 • g z ∂μ)
    ((∫ z, g z ∂μ) - ∫ z, contactCut p R z.2 • g z ∂μ)

lemma bound_supported {μ : Measure (ℝ × E)} {g : ℝ × E → E}
    (hg : Integrable g μ) (p : E) {r : ℝ} {W : Potential}
    (hW : ∀ u, W u ∈ Icc (0:ℝ) 1) (hs : ∀ u, W u ≠ 0 → td u p ≤ r) :
    ‖∫ z, W z.2 • g z ∂μ‖ ≤ ∫ z in {z : ℝ × E | td z.2 p ≤ r}, ‖g z‖ ∂μ := by
  have hm := measurableSet_le (source_dist_cont p).measurable (measurable_const (a := r))
  rw [← integral_indicator hm]
  refine (norm_integral_le_integral_norm _).trans <|
    integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hg.norm.indicator hm) (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hW _).1]
  by_cases hz : W z.2 = 0
  · rw [hz,zero_mul]
    exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  · rw [indicator_of_mem (show z ∈ {z : ℝ × E | td z.2 p ≤ r} from hs _ hz)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW _).2

theorem complement_estimate (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) (hdirect : DirectEstimate K χ X τ)
    {L : ℝ} (hL : 0 < L) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (w : Window) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (t ε b B B' : ℝ),
      w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 → w.aMax ≤ 1/4 →
      ε ∈ Ioo (0:ℝ) (1/4) → LinearData K χ X Y U w f t ε b B B' → ∀ p q : E,
      let d := td p q
      0 < d → ∀ A : ℝ, 0 ≤ A →
      (d ≤ 1/16 → ‖∫ z, contactCut p (contactRadius d ε L) z.2 •
        shiftTerm χ ε Y U f p q z ∂winMeasure w t‖ ≤ A) →
      ‖shiftForce χ ε Y U w t f p q‖ ≤ A + C * B * Λ w t f d := by
  obtain ⟨δ₁,D,hδ₁,hD,hdir⟩ := hdirect
  obtain ⟨δ₂,hδ₂,hnear⟩ := small_shift hχ hτ hc hi
  obtain ⟨δ₃,R,hδ₃,_,hrec⟩ := recover_uniform hτ hc hi
  let M := max 16 (2*L)
  obtain ⟨C,hC,hsmall⟩ := hnear M (by unfold M; positivity)
  refine ⟨min δ₁ (min δ₂ δ₃),max C D,by positivity,by positivity,?_⟩
  intro w Y U f t ε b B B' hw hη hsm hlen ha he h p q d hd A hA hfar
  obtain ⟨hη₁,hη'⟩ := le_min_iff.mp hη
  obtain ⟨hs₁,hs'⟩ := le_min_iff.mp hsm
  obtain ⟨hs₂,hs₃⟩ := le_min_iff.mp hs'
  have hj := hrec w Y t hw hs₃ h.2.2.2.2.1
  have hg := shift_integrable hχ he h (fun s hs u => ((hj s hs).1 u).1) p q
  have hn := hsmall w Y U f t ε b B B' hw (le_min_iff.mp hη').1 hs₂ hlen he h p q hd
  have hΛ := (powerWeight_nonneg w t f hd.le).trans (weight_le_Λ w t f hd.le (td_le_one p q))
  have hmono {x : ℝ} (hx : x ≤ max C D) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx h.2.2.1) hΛ
  have hsmall' := hn.trans (hmono (le_max_left C D))
  have he' := he.1
  by_cases hd' : d ≤ 1/16
  · let r := contactRadius d ε L
    have hr : 0 < r := contactRadius_pos hd he' hL
    refine (complement_bound hg p hr).trans (add_le_add (hfar hd') ?_)
    let W := fun u => 1 - contactCut p r u
    have hW (u) : W u ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (contactCut_range _ _ _).2,sub_le_self _ (contactCut_range _ _ _).1⟩
    have hs (u) (hu : W u ≠ 0) : td u p ≤ 2*r := by
      exact le_of_not_gt fun hx => hu (sub_eq_zero.mpr (contactCut_one hr hx.le).symm)
    rcases le_total ((4*ε)^3/d^2) (L*(d+ε)) with hx|hx
    · have ht : 2*r ≤ M*(d+ε) := by
        unfold r contactRadius
        rw [max_eq_left hx,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hd.le he'.le)
      have hn'' := bound_supported (r := M*(d+ε)) (W := W) hg p hW
        (fun u hu => (hs u hu).trans ht)
      exact hn''.trans hsmall'
    · refine (hdir w Y U f t ε b B B' hw hη₁ hs₁ hlen ha he h p q hd W
        (continuous_const.sub (contactCut_cont _ _)) hW ?_).trans (hmono (le_max_right C D))
      intro u hu
      have hy : r = (4*ε)^3/d^2 := max_eq_right hx
      rw [← hy]
      exact hs u hu
  · refine le_trans ?_ (le_add_of_nonneg_left hA)
    have hf : 1 ≤ M*(d+ε) := by
      apply le_trans (b := 16*(d+ε)) (by linarith only [hd',he'])
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hd.le he'.le)
    have hn' := bound_supported hg p (W := fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
      (fun u _ => (td_le_one u p).trans hf)
    simpa only [one_smul,shiftForce] using hn'.trans hsmall'

end ColdSheet.Three.Geometry
