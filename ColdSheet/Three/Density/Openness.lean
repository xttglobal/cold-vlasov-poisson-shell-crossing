/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Large
import ColdSheet.Three.Density.Dependence

/-! # Openness from the localized scale bound of Section 12 -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Density

variable {K : Field} {Γ φ : Potential} {X : Sheet} {τ η C r : ℝ}

theorem besov_of_small_scales (hg : IsGreen Γ K) (hi : Inputs X τ) (hτ : 0 < τ)
    (hη : 0 < η) (hC : 0 < C) (hr : 0 < r)
    -- Hypothesis: the small-scale force estimate in Section 12.2.
    (hscale : ∀ t ∈ Ico 0 τ, ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
      (∀ q, ‖fderiv ℝ Y q - A X t q‖ ≤ η) → ∀ l ∈ Ioc (0 : ℝ) 1,
      (∀ q, l ≤ jac Y q) → ∀ j, scale j < r →
        modulus (F K Y) (scale j) ≤ C / l * (2 + seminorm Y) * envelope Y (scale j)) :
    ∃ D : ℝ, 0 < D ∧ BesovEstimate K X τ (η/2) D := by
  obtain ⟨M,hM,hlarge⟩ := large_scales hg hr
  have hm : 0 < max C M := hC.trans_le (le_max_left _ _)
  refine ⟨32 * max C M,mul_pos (by norm_num) hm,besov_of_scales hg hm.le ?_⟩
  intro t ht Y hy hs hb hnear l hl hd j
  have hu {B : ℝ} (hle : B ≤ max C M) :
      B / l * (2+seminorm Y) * envelope Y (scale j) ≤
      max C M / l * (2+seminorm Y) * envelope Y (scale j) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hle hl.1.le) (add_nonneg zero_le_two (seminorm_nonneg _)))
        (envelope_nonneg _ _)
  rcases lt_or_ge (scale j) r with hj|hj
  · refine le_trans ?_ (hu (le_max_left _ _))
    rcases lt_or_eq_of_le ht.2 with ht'|ht'
    · exact hscale t ⟨ht.1,ht'⟩ Y hy hs hb
        (fun q => (hnear q).trans (half_le_self hη.le)) l hl hd j hj
    · subst t
      obtain ⟨u,hclose,hu⟩ := (((hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).1 _
        (half_pos hη)).and (Ioo_mem_nhdsLT hτ)).exists
      refine hscale u (Ioo_subset_Ico_self hu) Y hy hs hb ?_ l hl hd j hj
      intro q
      refine (norm_sub_le_norm_sub_add_norm_sub _ (A X τ q) _).trans ?_
      rw [norm_sub_rev (A X τ q)]
      exact (add_le_add (hnear q) (hclose.1 q)).trans_eq (add_halves _)
  · exact (hlarge Y hy hs hb l hl.1 hd j hj).trans (hu (le_max_right _ _))

theorem openG_of_besov (hg : IsGreen Γ K) (hfirst : FirstCrossing K) (hbefore : Before K)
    (hbesov : ∀ φ, InG K φ → ∀ X, Classical K φ X (Ico 0 (tStar K φ)) → Inputs X (tStar K φ) →
      ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ BesovEstimate K X (tStar K φ) η C) : OpenG K := by
  intro φ hφ
  obtain ⟨X,hX,hi⟩ := hbefore φ hφ
  obtain ⟨_,hT,Y,hY,hlim⟩ := hfirst φ hφ.1
  have hlim' : Tendsto (fun t => ⨅ q, J X t q) (𝓝[<] (tStar K φ)) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have he := (classicalAgreement hg _ _ _ _ hY hX t
      (Ioo_subset_Ico_self ht) (Ioo_subset_Ico_self ht)).1
    simp only [J,A,he]
  obtain ⟨η,C,hη,hC,hest⟩ := hbesov φ hφ X hX hi
  exact open_at hg hφ hX hi hT hlim' hη hC hest
    (compact_dependence hg hφ.1 hX hi hη hC hest)

theorem openG_of_scales (hg : IsGreen Γ K) (hfirst : FirstCrossing K) (hbefore : Before K)
    -- Hypothesis: the small-scale force estimate in Section 12.2.
    (hscale : ∀ φ, InG K φ → ∀ X, Classical K φ X (Ico 0 (tStar K φ)) →
      Inputs X (tStar K φ) → ∃ η C r : ℝ, 0 < η ∧ 0 < C ∧ 0 < r ∧
      ∀ t ∈ Ico 0 (tStar K φ), ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
      (∀ q, ‖fderiv ℝ Y q - A X t q‖ ≤ η) → ∀ l ∈ Ioc (0 : ℝ) 1,
      (∀ q, l ≤ jac Y q) → ∀ j, scale j < r →
        modulus (F K Y) (scale j) ≤ C / l * (2 + seminorm Y) * envelope Y (scale j)) :
    OpenG K := by
  apply openG_of_besov hg hfirst hbefore
  intro φ hφ X hX hi
  obtain ⟨η,C,r,hη,hC,hr,h⟩ := hscale φ hφ X hX hi
  obtain ⟨D,hD,hb⟩ := besov_of_small_scales hg hi (hfirst φ hφ.1).2.1 hη hC hr h
  exact ⟨_,_,half_pos hη,hD,hb⟩

end ColdSheet.Three.Density
