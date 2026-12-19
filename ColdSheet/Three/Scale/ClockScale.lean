/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before
import ColdSheet.Three.Density.Large
import ColdSheet.Three.Density.Dependence
import ColdSheet.Three.Density.WavePrefix

/-! # The square-root loss on compact and terminal intervals -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {K : Field} {Γ φ ψ : Potential} {X Y : Sheet} {τ T η C r a t κ D : ℝ}

def RootScales (K : Field) (X : Sheet) (τ η C : ℝ) : Prop :=
  ∀ t ∈ Ico 0 τ, ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
    (∀ q, ‖fderiv ℝ Y q - A X t q‖ ≤ η) → ∀ l ∈ Ioc (0 : ℝ) 1,
    (∀ q, l ≤ jac Y q) → ∀ j,
      modulus (F K Y) (scale j) ≤ C / (l * √l) * (2 + seminorm Y) * envelope Y (scale j)

private lemma root_loss_le {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1) : l * √l ≤ l :=
  mul_le_of_le_one_right hl.1.le (sqrt_le_one.mpr hl.2)

lemma root_scales_all (hg : IsGreen Γ K) (hC : 0 < C) (hr : 0 < r)
    (hscale : ∀ t ∈ Ico 0 τ, ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
      (∀ q, ‖fderiv ℝ Y q - A X t q‖ ≤ η) → ∀ l ∈ Ioc (0 : ℝ) 1,
      (∀ q, l ≤ jac Y q) → ∀ j, scale j < r →
        modulus (F K Y) (scale j) ≤ C / (l * √l) * (2 + seminorm Y) * envelope Y (scale j)) :
    ∃ B, 0 < B ∧ RootScales K X τ η B := by
  obtain ⟨M,_,hlarge⟩ := large_scales hg hr
  have hm : 0 < max C M := hC.trans_le (le_max_left _ _)
  refine ⟨_,hm,?_⟩
  intro t ht Y hy hs hb hnear l hl hd j
  have hu {B u : ℝ} (hle : B ≤ max C M) (hlu : l * √l ≤ u) :
      B / u * (2+seminorm Y) * envelope Y (scale j) ≤
      max C M / (l * √l) * (2+seminorm Y) * envelope Y (scale j) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div₀ hm.le hle (mul_pos hl.1 (sqrt_pos_of_pos hl.1)) hlu)
      (add_nonneg zero_le_two (seminorm_nonneg _))) (envelope_nonneg _ _)
  rcases lt_or_ge (scale j) r with hj|hj
  · exact (hscale t ht Y hy hs hb hnear l hl hd j hj).trans (hu (le_max_left _ _) le_rfl)
  · exact (hlarge Y hy hs hb l hl.1 hd j hj).trans (hu (le_max_right _ _) (root_loss_le hl))

/-- Stop the reference sheet strictly after the compact interval. All nearby
lifts there admit a common positive lower determinant, so the loss is bounded. -/
theorem compact_dependence_root (hg : IsGreen Γ K) (hφ : InG K φ)
    (hx : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) (hη : 0 < η) (hC : 0 < C)
    (hest : RootScales K X τ η C) :
    ∀ a ∈ Ioo 0 τ, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧
      ∀ ψ, Datum ψ → bNorm (ψ - φ) < r → ∀ (Y : Sheet) (T : ℝ),
        Classical K ψ Y (Ico 0 T) → ∀ s ∈ Ico 0 T, s ≤ a →
          seminorm (Y.x s - X.x s) ≤ δ ∧ seminorm (Y.v s - X.v s) ≤ δ := by
  intro a ha δ hδ
  obtain ⟨b,hab,hb⟩ := exists_between ha.2
  obtain ⟨l,hl,d,hd,hdet⟩ := det_neighborhood hx hi hb
  obtain ⟨hz,hiz⟩ := inputs_from_classical hg hφ (ha.1.trans hab) (classical_prefix hx hb.le)
  let B := C / (l * √l)
  have hB : 0 < B := div_pos hC (mul_pos hl.1 (sqrt_pos_of_pos hl.1))
  have hlocal : BesovEstimate K (closeSheet K X) b (min η d) (32*B) := by
    refine besov_of_scales hg hB.le ?_
    intro u hu Z hZ hc hbij hnear m hm _ j
    have hu' := Icc_subset_Ico_right hb hu
    have he : A (closeSheet K X) u = A X u := by unfold A; rw [(close_eq hx.1 hu').1]
    rw [he] at hnear
    have hJ (q) := hdet u hu q _ ((le_min_iff.mp (hnear q)).2)
    refine (hest u hu' Z hZ hc hbij (fun q => (le_min_iff.mp (hnear q)).1)
      l hl hJ j).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hm.1).mpr (mul_le_of_le_one_right hB.le hm.2))
      (add_nonneg zero_le_two (seminorm_nonneg _))) (envelope_nonneg _ _)
  obtain ⟨r,hr,hdep⟩ := compact_dependence hg hφ.1 hz hiz (lt_min hη hd)
    (mul_pos (by norm_num) hB) hlocal a ⟨ha.1,hab⟩ δ hδ
  refine ⟨r,hr,?_⟩
  intro ψ hψ hn Y T hy s hs hsa
  have he := close_eq hx.1 (t := s) ⟨hs.1,hsa.trans_lt ha.2⟩
  simpa only [he.1,he.2] using hdep ψ hψ hn Y T hy s hs hsa

lemma root_moment_force (hg : IsGreen Γ K) (hY : Classical K ψ Y (Ico 0 T))
    (hest : RootScales K X τ η C) (hC : 0 ≤ C) (hκ : 0 < κ)
    (ha : a ∈ Ico 0 τ) {s : ℝ} (hs : s ∈ Ico 0 T)
    (hnear : ∀ p, ‖A Y s p - A X a p‖ ≤ η)
    (hD : 2 + seminorm (Y.x s) ≤ D)
    (hl : κ * (t-s) ∈ Ioc (0:ℝ) 1) (hdet : ∀ q, κ * (t-s) ≤ J Y s q) :
    (∃ M : ℝ, ∀ p, ‖F K (Y.x s) p‖ ≤ M) ∧
    Summable (fun j => modulus (F K (Y.x s)) (scale j)) ∧
    (t-s)*seminorm (F K (Y.x s)) ≤ (32*C / (κ * √κ) * D^2) / √(t-s) := by
  have hy := (hY.1.2.1 s hs).1
  have hc := slice_smooth hY.1.2.2.1 hs
  have hi := hy.bijective hc (hY.2 s hs)
  obtain ⟨M,hM⟩ := force_bounded hg.2.1 hg.2.2.2.1 hl.1 hy hc hi.1 hdet
  have hp := mul_pos hl.1 (sqrt_pos_of_pos hl.1)
  obtain ⟨hsum,hb⟩ := force_norm_of_scales hg.2.1 hg.2.2.2.1 hp hC hy hc hi.1
    (fun q => (root_loss_le hl).trans (hdet q)) (hest a ha _ hy hc hi hnear _ hl hdet)
  refine ⟨⟨M,fun p => (hM p).2⟩,hsum,?_⟩
  have hd := pos_of_mul_pos_right hl.1 hκ.le
  have hn := Real.iSup_nonneg (fun p => norm_nonneg (fderiv ℝ (F K (Y.x s)) p))
  have h₁ := (le_add_of_nonneg_right hn).trans hb
  refine (mul_le_mul_of_nonneg_left h₁ hd.le).trans ?_
  have h₂ := pow_le_pow_left₀ (add_nonneg zero_le_two (seminorm_nonneg _)) hD 2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hC) hp.le)) hd.le).trans_eq ?_
  rw [sqrt_mul hκ.le]
  field_simp

end ColdSheet.Three.Density
