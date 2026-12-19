/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.BootstrapPrimitive
import ColdSheet.Three.Early.BootstrapMixed

/-! # Inserting the deformation in the linear estimate

The mixing segment is constant. Its radius may be taken arbitrarily
small. We scale the test direction by the same amount as the radius. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace ColdSheet.Three.Early
open Sheet

variable {K : Field} {χ φ : Potential} {X Y : Sheet} {w : Window}
  {t r u T B b ε : ℝ} {v : E}

private lemma small_apply {P : Mat} {z : ℝ} (hb : 0 ≤ b) (hB : 0 < B)
    (hv : ‖v‖ ≤ b/B) (h : ‖P‖ ≤ B * z) : ‖P v‖ ≤ b*z := by
  refine (P.le_opNorm v).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_)
  refine (mul_le_mul_of_nonneg_right h (div_nonneg hb hB.le)).trans_eq ?_
  field_simp

private lemma direction_control (hb : 0 ≤ b) (hB : 0 < B) (hB' : w.BStar ≤ B)
    (hv : ‖v‖ ≤ b/B) (hmix : Mixed Y w u B)
    {s : ℝ} (hs : s ∈ w.interval u) (ha : HolderBound (A Y s) (w.α s) w.BStar) :
    HolderBound (direction Y v s) (w.α s) b ∧
    ∀ z ∈ Ico w.start s, ∀ p q, ‖(direction Y v s p - direction Y v z p) -
      (direction Y v s q - direction Y v z q)‖ ≤
      b * Real.sqrt (s-z) * td p q ^ w.α s * (1 - Real.log (td p q)) := by
  constructor
  · intro p q
    have hA : ‖A Y s p - A Y s q‖ ≤ B * td p q ^ w.α s :=
      (ha p q).trans (mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg (td_nonneg _ _) _))
    have h := small_apply hb hB hv hA
    rw [ContinuousLinearMap.sub_apply] at h
    exact h
  · intro z hzs p q
    have hd := td_nonneg p q
    have h₁ := hmix s hs z ⟨hzs.1,hzs.2.le⟩ p q
    have h₂ := small_apply hb hB hv h₁
    simp only [ContinuousLinearMap.sub_apply] at h₂
    unfold direction
    rw [sub_sub_sub_comm]
    refine h₂.trans ?_
    unfold gain
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (Real.rpow_nonneg hd _)) hb).trans_eq ?_
    ring

lemma direction_data (he : 0 < ε) (hy : SoftSheet K χ ε φ Y T)
    (hs : 0 ≤ w.start) (hu : u ≤ T) (hm : MapClass X Y w u)
    (ht : t ∈ w.interval u) (hr : r ∈ w.interval t)
    (hb : b ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hB' : w.BStar ≤ B)
    (hv : ‖v‖ ≤ b/B) (hmix : Mixed Y w u B) :
    LinearData K χ X Y (direction Y v) w (cut t r) t ε b b b := by
  have h := mapClass_mono hm ht
  have hi : w.interval t ⊆ w.interval u := Icc_subset_Icc_right ht.2
  refine ⟨he,⟨hb.1.le,hb.2⟩,hb.1.le,hb.1.le,h,?_,?_,?_,
    (cut_lip _ _).lipschitzOnWith,?_,?_⟩
  · refine ⟨fun _ => Y,0,⟨le_rfl,zero_le_one⟩,?_,?_⟩
    · intro _
      refine ⟨h,⟨ε,⟨he.le,le_rfl⟩,Stability.smooth_eq hy hs (ht.2.trans hu)⟩,?_⟩
      intro s _ p q
      simp only [Pi.sub_apply,sub_self,norm_zero]
      exact mul_nonneg hb.1.le (Real.rpow_nonneg (td_nonneg _ _) _)
    · intro s _
      simp
  · exact h.2.1.2.2.1.clm_apply continuousOn_const
  · exact fun s hz => direction_control hb.1.le hB hB' hv hmix (hi hz)
      (h.2.2.2.2.2.2 s hz).2.2.2.1
  · simp [cut,min_eq_left (sub_nonneg.mpr hr.2)]
  · exact (weightSup_cut ht.1 hr.2).trans (by
      have h₁ := h.1.2
      have h₂ := hr.1
      unfold Window.start at h₂
      linarith only [h₁,h₂])

end ColdSheet.Three.Early
