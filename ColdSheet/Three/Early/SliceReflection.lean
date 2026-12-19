/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.SlicePair
import ColdSheet.Three.Density.Translate
import ColdSheet.Three.Before.Periodic

/-! # A weighted force estimate on one reflected slice
Only the lower distance bound on the support and its reflection is
needed. No density in physical space is assumed. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Early
open Geometry Limit

variable {Γ χ : Potential} {K : Field} {β M D k : ℝ}

lemma td_negative (x : E) : td (-x) 0 = td x 0 := by
  have hneg : proj (-x) = -proj x := by rw [← zero_sub,proj_sub,proj_zero,zero_sub]
  simp only [td,torusDist,hneg,proj_zero,Pi.neg_apply,Pi.zero_apply,dist_zero_right,norm_neg]

theorem slice_reflection (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hk : 0 < k) (hM : 0 < M) (hD : 0 < D) (hβ : 0 < β) :
    ∃ G : ℝ, 0 < G ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ δ ∈ Ioc (0:ℝ) 1,
      ∀ (d a : Potential) (Z : Field),
      Measurable d → (∀ x, d x ∈ Icc (0:ℝ) 1) →
      (∀ j, dq.real (region d j) ≤ D * scale j ^ 2) →
      (∀ z, ‖a z‖ ≤ M) → (∀ z, ‖a z - a (-z)‖ ≤ M * d z ^ β) →
      (∀ z, a z ≠ 0 ∨ a (-z) ≠ 0 →
        k*(δ+d z) ≤ ε+td (Z z) 0 ∧ k*(δ+d z) ≤ ε+td (Z (-z)) 0 ∧
        td (Z z) (-Z (-z)) ≤ M * (δ+d z*d z^β)) →
      let f := fun z => a z • softened K χ ε (Z z)
      Continuous f → Periodic3 f → ‖∫ z, f z ∂dq‖ ≤ G := by
  obtain ⟨C,hC,hpair⟩ := reflected_kernel hg hχ hk hM hβ
  have hpos : 0 < 1-(2⁻¹:ℝ)^β :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  refine ⟨8*C*D * (2 + 1/(1-(2⁻¹:ℝ)^β)),by positivity,?_⟩
  intro ε he δ hδ d a Z hd hd' hc ha hab hz f hf hp
  let u := fun z => f z + f (-z)
  have hn : Continuous (fun z => f (-z)) := hf.comp continuous_neg
  have hi : Integrable u dq := integrable_dq_cont (hf.add hn)
  have hb (z) : ‖u z‖ ≤ C * (δ + d z * d z ^ β) / (δ+d z)^3 := by
    by_cases h : a z ≠ 0 ∨ a (-z) ≠ 0
    · obtain ⟨hx,hy,hxy⟩ := hz z h
      have h' := hpair ε he δ hδ.1 (d z) (hd' z) (a z) (a (-z)) (Z z) (-Z (-z))
        (ha z) (hab z) hx (by rw [td_negative]; exact hy) hxy
      rw [neg_neg] at h'
      exact h'
    · push Not at h
      have h1 := hδ.1
      have h2 := (hd' z).1
      simp only [u,f,h.1,h.2,zero_smul,add_zero,norm_zero]
      positivity
  have h := (norm_integral_le_integral_norm u (μ := dq)).trans
    (slice_integral hC.le hD.le hδ hβ hd hd' hc hi.norm hb)
  have hrefl : (∫ z, f (-z) ∂dq) = ∫ z, f z ∂dq := by
    simpa only [zero_sub] using integral_sub_dq hp hf.measurable 0
  unfold u at h
  rw [integral_add (integrable_dq_cont hf) (integrable_dq_cont hn),hrefl,← two_smul ℝ,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans h

end ColdSheet.Three.Early
