/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Variation
import ColdSheet.Three.Sheet.Unique
import ColdSheet.Three.Geometry.Velocity

/-! # Convex interpolation of sheet kinematics
The spatial derivative of velocity is used only on the joint
full-measure set for the two sheets at the selected time. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Sheet

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b c t : ℝ} {X Y : Sheet} {I : Set ℝ}

def blend (a : ℝ) (x y : H) : H := x + a • (y-x)

lemma blend_sub (a : ℝ) (x y u v : H) :
    blend a x y - blend a u v = blend a (x-u) (y-v) := by unfold blend; module

lemma blend_sub_const (a : ℝ) (x y u : H) :
    blend a x y - u = blend a (x-u) (y-u) := by unfold blend; module

lemma blend_norm (ha : a ∈ Icc (0:ℝ) 1) {x y : H} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ c) :
    ‖blend a x y‖ ≤ (1-a)*b + a*c := by
  have h := sub_nonneg.mpr ha.2
  rw [show blend a x y = (1-a) • x + a • y by unfold blend; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h,Real.norm_of_nonneg ha.1]
  exact add_le_add (mul_le_mul_of_nonneg_left hx h) (mul_le_mul_of_nonneg_left hy ha.1)

lemma blend_le (ha : a ∈ Icc (0:ℝ) 1) {x y : H} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) :
    ‖blend a x y‖ ≤ b := (blend_norm ha hx hy).trans_eq (by ring)

lemma mix_x (X Y : Sheet) (a t : ℝ) (q : E) :
    (mix X Y a).x t q = blend a (X.x t q) (Y.x t q) := rfl

lemma mix_v (X Y : Sheet) (a t : ℝ) (q : E) :
    (mix X Y a).v t q = blend a (X.v t q) (Y.v t q) := rfl

lemma mix_A (a : ℝ) (hX : Regularity X I) (hY : Regularity Y I) (ht : t ∈ I) (q : E) :
    A (mix X Y a) t q = blend a (A X t q) (A Y t q) := by
  have hx := (hX.2.1 t ht q).hasFDerivAt
  have hy := (hY.2.1 t ht q).hasFDerivAt
  exact (hx.add ((hy.sub hx).const_smul a)).fderiv

lemma mix_DV (a : ℝ) (hX : Regularity X I) (hY : Regularity Y I) (ht : t ∈ I) :
    ∀ᵐ q ∂dq, DV (mix X Y a) t q = blend a (DV X t q) (DV Y t q) := by
  filter_upwards [velocity_diff_ae hX.2.2.2 ht,velocity_diff_ae hY.2.2.2 ht] with q hx hy
  exact (hx.hasFDerivAt.add ((hy.hasFDerivAt.sub hx.hasFDerivAt).const_smul a)).fderiv

lemma mix_regular (hX : Regularity X I) (hY : Regularity Y I) (ha : a ∈ Icc (0:ℝ) 1) :
    Regularity (mix X Y a) I := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨hl,hp,hd⟩ := hX.1 t ht
    obtain ⟨hl',hp',hd'⟩ := hY.1 t ht
    refine ⟨fun p q he => ?_, fun p q he => ?_, fun q => ?_⟩
    · change (mix X Y a).x t p - p = (mix X Y a).x t q - q
      rw [mix_x,mix_x,blend_sub_const,blend_sub_const]
      exact congrArg₂ (blend a) (hl p q he) (hl' p q he)
    · rw [mix_v,mix_v,hp p q he,hp' p q he]
    · exact (hd q).add (((hd' q).sub (hd q)).const_smul a)
  · intro t ht
    exact (hX.2.1 t ht).add (((hY.2.1 t ht).sub (hX.2.1 t ht)).const_smul a)
  · exact (hX.2.2.1.add ((continuousOn_const (c := a)).smul (hY.2.2.1.sub hX.2.2.1))).congr
      fun z hz => mix_A a hX hY hz.1 z.2
  · obtain ⟨L,hL,hl⟩ := hX.2.2.2
    obtain ⟨M,hM,hm⟩ := hY.2.2.2
    refine ⟨(1-a)*L+a*M,add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hL)
      (mul_nonneg ha.1 hM),?_⟩
    intro s hs t ht p q
    rw [mix_v,mix_v,blend_sub,add_mul,mul_assoc,mul_assoc]
    exact blend_norm ha (hl s hs t ht p q) (hm s hs t ht p q)

end ColdSheet.Three.Sheet
