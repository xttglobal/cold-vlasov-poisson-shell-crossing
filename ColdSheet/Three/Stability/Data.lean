/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Comparison
import ColdSheet.Three.Stability.Contraction
import ColdSheet.Three.Stability.Weights

/-! # Linear data from simultaneous increment control with nonzero initial error -/
noncomputable section
open Set Filter MeasureTheory
namespace ColdSheet.Three.Stability
open Sheet
variable {K : Field} {χ φ : Potential} {R X Y : Sheet} {w : Window}
    {T t r C σ ε e b : ℝ}

theorem bounds (hb : 0 ≤ b) (ht : t ∈ w.interval T)
    (hstart : ∀ p q, ‖pair X Y w.start p q‖ ≤ b/4 * td p q)
    (ha : ∀ z ∈ w.interval T, w.α z ∈ Icc (0:ℝ) 1)
    (hc : Control X Y w.α w.start T (3*b/4)) :
    ∀ z ∈ w.interval t, HolderBound ((Y.x-X.x) z) (w.α z) b ∧
      ∀ v ∈ Ico w.start z, ∀ p q,
      ‖((Y.x-X.x) z p - (Y.x-X.x) v p) - ((Y.x-X.x) z q - (Y.x-X.x) v q)‖ ≤
        b * Real.sqrt (z-v) * td p q ^ w.α z * (1-Real.log (td p q)) := by
  intro z hz
  have hzt : z ∈ w.interval T := ⟨hz.1,hz.2.trans ht.2⟩
  constructor
  · intro p q
    have hd := td_nonneg p q
    have hα := ha z hzt
    have hp := Real.rpow_le_rpow_of_exponent_ge' hd (td_le_one p q) hα.1 hα.2
    rw [Real.rpow_one] at hp
    rw [show (Y.x-X.x) z p - (Y.x-X.x) z q = pair X Y z p q by
      simp only [pair,Pi.sub_apply]; abel]
    have hinc := hc z hzt w.start ⟨le_rfl,hz.1⟩ p q
    refine (norm_le_norm_sub_add _ (pair X Y w.start p q)).trans ?_
    exact (add_le_add (hinc.trans (mul_le_mul_of_nonneg_left (gain_le hd) (by positivity)))
      ((hstart p q).trans (mul_le_mul_of_nonneg_left hp (by positivity)))).trans_eq (by ring)
  · intro v hv p q
    rw [show ((Y.x-X.x) z p - (Y.x-X.x) v p) - ((Y.x-X.x) z q - (Y.x-X.x) v q) =
        pair X Y z p q - pair X Y v p q by simp only [pair,Pi.sub_apply]; abel]
    refine (hc z hzt v ⟨hv.1,hv.2.le⟩ p q).trans ?_
    have hd := td_nonneg p q
    refine (mul_le_mul_of_nonneg_right (show 3*b/4 ≤ b by linarith)
      (gain_nonneg hd (td_le_one p q))).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (min_le_right _ _) (Real.rpow_nonneg hd _)) hb).trans_eq (by ring)

/-- Compare the two maps at the larger of their smoothing lengths. -/
theorem variation (hs : SoftBounds K χ) (he : e ∈ Ioc (0:ℝ) ε)
    (hX : SoftSheet K χ e φ X T) (hY : SoftSheet K χ ε φ Y T)
    (hmap : ∀ l ∈ Icc (0:ℝ) 1, MapClass R (mix X Y l) w T)
    (hlin : LinearEstimate K χ R w ε C) (hC : 0 ≤ C) (hα : w.aMax ≤ 1/4)
    (hσ : 20*C*σ ≤ 1) (h1 : T-w.start ≤ 1) (hshort : (T-w.start)^(1/4:ℝ) ≤ σ)
    (hslope : ∀ t ∈ w.interval T, ∀ z ∈ w.interval t, cut t w.start z ≤ σ * (w.α z - w.α t))
    (hs0 : 0 ≤ w.start) (hb : b ∈ Ioc (0:ℝ) 1)
    (hstart : ∀ p q, ‖pair X Y w.start p q‖ ≤ b/4 * td p q)
    (ha : ∀ z ∈ w.interval T, w.α z ∈ Icc (0:ℝ) 1)
    (hc : Control X Y w.α w.start T (3*b/4))
    (ht : t ∈ w.interval T) (hr : r ∈ w.interval t)
    {p q : E} (hd : 0 < td p q) (hfar : b ≤ td p q ^ (1-w.α t)) :
    let G := fun U => weighted (softened K χ ε) U (w.interval t) (cut t r) p -
      weighted (softened K χ ε) U (w.interval t) (cut t r) q
    ‖G Y - G X‖ ≤ b/2 * gain (w.α t) (t-r) (td p q) := by
  intro G
  have hmx : MapClass R X w T := by simpa only [mix_zero] using hmap 0 ⟨le_rfl,zero_le_one⟩
  have hmy : MapClass R Y w T := by simpa only [mix_one] using hmap 1 ⟨zero_le_one,le_rfl⟩
  have hε := he.1.trans_le he.2
  let V := fun l => linearForce (softened K χ ε) (mix X Y l) (Y.x-X.x) w t (cut t r)
  have hder : ∀ l ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun a => G (mix X Y a))
      (V l p - V l q) (Icc 0 1) l := by
    intro l _
    have hd' := weighted_deriv (mapClass_mono hmx ht).2.1 (mapClass_mono hmy ht).2.1
      (hs.1 ε hε) (cut_lip t r).continuous
    exact ((hd' p l).sub (hd' q l)).hasDerivWithinAt
  have heq1 : mix X Y 1 = Y := by cases Y; simp [mix,add_sub_cancel]
  have heq0 : mix X Y 0 = X := by cases X; simp [mix]
  have hu := norm_image_sub_le_of_norm_deriv_le_segment_01' hder (C := b/2 * gain (w.α t) (t-r) (td p q))
  simp only [heq0,heq1] at hu
  apply hu
  intro l hl
  have hl' := Ico_subset_Icc_self hl
  have hdata := mix_linearData_of_control (K := K) (χ := χ) hl' hε hmx hmy (hmap l hl')
    ⟨e, ⟨he.1.le,he.2⟩,smooth_eq hX hs0 le_rfl⟩
    ⟨ε, ⟨hε.le,le_rfl⟩,smooth_eq hY hs0 le_rfl⟩ ht hr hb (bounds hb.1.le ht hstart ha hc)
  have hh := sub_le_sub ht.2 hr.1
  refine linear_cut hlin hdata hC hα hσ hr.2 (hh.trans h1)
    ((Real.rpow_le_rpow (sub_nonneg.mpr hr.2) hh (by norm_num : (0:ℝ) ≤ 1/4)).trans hshort)
    ?_ hd hfar
  intro z hz
  exact (min_le_min le_rfl (sub_le_sub_left hr.1 t)).trans (hslope t ht z hz)

end ColdSheet.Three.Stability
