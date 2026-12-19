/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.BallCount
import ColdSheet.Three.Before.Time

/-! # Lower distance on the entire pre-crossing interval

The inverse bound on the Euclidean cover descends to the flat metric.
Half the lower bound survives the corresponding gradient perturbation.
-/
noncomputable section
open Set Filter MeasureTheory
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window} {τ t k : ℝ}

lemma uniform_pre (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ico 0 τ, ∀ q, ‖A X s q‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := endpoint_bound hτ hi
  obtain ⟨a,ha,hh⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h
  have hsub : Icc 0 a ×ˢ cube ⊆ Ico 0 τ ×ˢ (univ : Set E) :=
    prod_mono (Icc_subset_Ico_right ha) (subset_univ _)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    (hc.1.continuous_A.mono hsub)
  refine ⟨max M C,hM.trans (le_max_left _ _),fun s hs q => ?_⟩
  rcases le_total a s with hle | hle
  · exact (hh (show s ∈ Ico a τ from ⟨hle,hs.2⟩) q).trans (le_max_left _ _)
  · have hh' : ‖A X s (rep (proj q))‖ ≤ C := hC (s,rep (proj q)) ⟨⟨hs.1,hle⟩,rep_mem _⟩
    have he : A X s (rep (proj q)) = A X s q := lift_deriv (hc.1.2.1 s hs).1 _ _ (proj_rep _)
    rw [he] at hh'
    exact hh'.trans (le_max_right _ _)

lemma lift_lower_td {f : Field} (hf : Lift f) (hk : 0 ≤ k)
    (h : ∀ p q, k * ‖p-q‖ ≤ ‖f p - f q‖) (p q : E) : k * td p q ≤ td (f p) (f q) := by
  obtain ⟨y,hy,hd⟩ := nearest (f p) (f q)
  let a := y - f p
  have ha : proj a = 0 := by unfold a; rw [proj_sub,hy,sub_self]
  have h' := h (p+a) q
  rw [translate hf ha,show f p + a = y by unfold a; abel,hd] at h'
  have h₁ := td_le_norm_sub (p+a) q
  unfold td at h₁
  rw [proj_add,ha,add_zero] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ hk).trans h'

theorem lower_pre (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ k : ℝ, 0 < k ∧ ∀ s ∈ Ico 0 τ, ∀ p q,
      k * (τ-s) * td p q ≤ td (X.x s p) (X.x s q) := by
  obtain ⟨M,hM,hb⟩ := uniform_pre hτ hc hi
  obtain ⟨C,hC,hd⟩ := det_lower_uniform M hM
  obtain ⟨c,hc0,hJ⟩ := hi.1
  refine ⟨c/C,div_pos hc0 hC,fun s hs => ?_⟩
  have hpos := mul_pos (div_pos hc0 hC) (sub_pos.mpr hs.2)
  have hl := (hc.1.2.1 s hs).1
  apply lift_lower_td hl hpos.le
  apply lift_lower hl (smooth_slice hc hs) (fun p => (hc.2 s hs p).ne') hpos
  intro p v
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm _ C]
  exact (mul_le_mul_of_nonneg_right (hJ s hs p) (norm_nonneg _)).trans (hd _ (hb s hs p) v)

lemma perturb_lower {f g : Field} (hf : Lift f) (hg : Lift g)
    (hdf : Differentiable ℝ f) (hdg : Differentiable ℝ g)
    (hl : ∀ p q, 2*k * td p q ≤ td (f p) (f q))
    (he : ∀ q, ‖fderiv ℝ g q - fderiv ℝ f q‖ ≤ k) (p q : E) :
    k * td p q ≤ td (g p) (g q) := by
  obtain ⟨p',hp',hd⟩ := nearest p q
  have hder (x : E) : HasFDerivAt (g-f) (fderiv ℝ g x - fderiv ℝ f x) x :=
    (hdg x).hasFDerivAt.sub (hdf x).hasFDerivAt
  have h := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hder x).hasFDerivWithinAt) (fun x _ => he x) (mem_univ q) (mem_univ p')
  rw [hd,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm] at h
  have ht := td_triangle (f p'-f q) (g p'-g q) 0
  have ht' := (td_le_norm_sub (g p'-g q) (f p'-f q)).trans h
  rw [td_comm] at ht'
  have h₁ (v : Field) : td (v p'-v q) 0 = td (v p') (v q) := by
    rw [← norm_wrap,sub_zero,norm_wrap]
  have h₂ := ht.trans (add_le_add_left ht' _)
  rw [h₁,h₁] at h₂
  unfold td at h₂
  rw [lift_td_eq hf hp',lift_td_eq hg hp'] at h₂
  have h₃ := hl p q
  unfold td at h₃ ⊢
  linarith only [h₂,h₃]

end ColdSheet.Three.Geometry
