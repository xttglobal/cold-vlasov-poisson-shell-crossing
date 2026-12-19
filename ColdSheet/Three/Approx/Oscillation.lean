/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Rank2.Scalar
import ColdSheet.Three.Base
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Integrating a subquadratic tidal singularity
Project on the displacement itself in the one-sided scalar comparison.
This only uses derivatives at interior points. -/
noncomputable section
open Set Real ColdSheet.Rank2
open scoped RealInnerProductSpace
namespace ColdSheet.Three.Approx
variable {y v a : ℝ → E} {s t T C B α : ℝ}

lemma compare_speed {f g : ℝ → ℝ} (hst : s ≤ t)
    (hy : ContinuousOn y (Icc s t)) (hf : ContinuousOn f (Icc s t))
    (hd : ∀ u ∈ Ioo s t, HasDerivAt y (v u) u)
    (hd' : ∀ u ∈ Ioo s t, HasDerivAt f (g u) u)
    (hb : ∀ u ∈ Ioo s t, ‖v u‖ ≤ g u) : ‖y t - y s‖ ≤ f t - f s := by
  let d := y t - y s
  have hg (u) (hu : u ∈ Ioo s t) : 0 ≤ g u := (norm_nonneg _).trans (hb u hu)
  have hl := le_of_deriv_nonpos (f := fun u => ⟪y u,d⟫ - f u * ‖d‖)
    (f' := fun u => ⟪v u,d⟫ - g u * ‖d‖) hst
    ((hy.inner continuousOn_const).sub (hf.mul continuousOn_const))
    (fun u hu => by
      have h := ((hd u hu).inner ℝ (hasDerivAt_const u d)).sub ((hd' u hu).mul_const ‖d‖)
      rw [inner_zero_right,zero_add] at h
      exact h)
    (fun u hu => sub_nonpos.mpr ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb u hu) (norm_nonneg _))))
  have h₀ : 0 ≤ f t - f s := sub_nonneg.mpr (neg_le_neg_iff.mp
    (le_of_deriv_nonpos (f := fun u => -f u) (f' := fun u => -g u) hst hf.neg (fun u hu => (hd' u hu).neg)
      (fun u hu => neg_nonpos.mpr (hg u hu))))
  have he : ⟪y t,d⟫ - ⟪y s,d⟫ = ‖d‖^2 := by
    rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq _
  change ‖d‖ ≤ _
  by_contra! hlt
  have hp := h₀.trans_lt hlt
  linarith only [he,hl,mul_lt_mul_of_pos_right hlt hp]

def speedCost (T B C α : ℝ) := B*T^(1-α) + C/(1-α)
def travelCost (T B C α : ℝ) := speedCost T B C α / α

lemma speedCost_pos (hT : 0 < T) (hB : 0 ≤ B) (hC : 0 < C) (hα : α < 1) :
    0 < speedCost T B C α :=
  add_pos_of_nonneg_of_pos (by positivity) (div_pos hC (sub_pos.mpr hα))

lemma travelCost_pos (hT : 0 < T) (hB : 0 ≤ B) (hC : 0 < C) (hα : α ∈ Ioo (0:ℝ) 1) :
    0 < travelCost T B C α := div_pos (speedCost_pos hT hB hC hα.2) hα.1

lemma speed_bound (ht : t ∈ Ico 0 T) (hα : α < 1) (hC : 0 < C)
    (hv : ContinuousOn v (Ico 0 T)) (hd : ∀ u ∈ Ioo 0 T, HasDerivAt v (a u) u)
    (h₀ : ‖v 0‖ ≤ B) (hb : ∀ u ∈ Ioo 0 T, ‖a u‖ ≤ C*(T-u)^(α-2)) :
    ‖v t‖ ≤ speedCost T B C α * (T-t)^(α-1) := by
  have hT := ht.1.trans_lt ht.2
  have hτ := sub_pos.mpr ht.2
  have ha := sub_pos.mpr hα
  have hs : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have ho : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  let f := fun u => C/(1-α)*(T-u)^(α-1)
  have hdf (u) (hu : u ∈ Ico 0 T) : HasDerivAt f (C*(T-u)^(α-2)) u := by
    refine ((((hasDerivAt_id' u).const_sub T).rpow_const
      (p := α-1) (Or.inl (sub_pos.mpr hu.2).ne')).const_mul (C/(1-α))).congr_deriv ?_
    rw [show α-1-1 = α-2 by ring]
    field_simp
    <;> ring
  have hl := compare_speed (y := v) (v := a) (f := f) (g := fun u => C*(T-u)^(α-2)) ht.1
    (hv.mono hs) (fun u hu => (hdf u (hs hu)).continuousAt.continuousWithinAt)
    (fun u hu => hd u (ho hu)) (fun u hu => hdf u (Ioo_subset_Ico_self (ho hu)))
    (fun u hu => hb u (ho hu))
  have hnn : 0 ≤ B := (norm_nonneg _).trans h₀
  have hbase : B ≤ B*T^(1-α)*(T-t)^(α-1) := by
    rw [mul_assoc]
    apply le_mul_of_one_le_right hnn
    have h := rpow_le_rpow hτ.le (sub_le_self T ht.1) ha.le
    rw [show α-1 = -(1-α) by ring,rpow_neg hτ.le,← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr h
  have hpos : 0 ≤ f 0 := by unfold f; rw [sub_zero]; positivity
  unfold speedCost
  rw [add_mul]
  exact (norm_le_norm_sub_add (v t) (v 0)).trans <|
    (add_le_add (hl.trans (sub_le_self _ hpos)) (h₀.trans hbase)).trans_eq (add_comm _ _)

theorem travel_bound (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 < C)
    (hy : ContinuousOn y (Ico 0 T)) (hv : ContinuousOn v (Ico 0 T))
    (hdy : ∀ u ∈ Ioo 0 T, HasDerivAt y (v u) u)
    (hdv : ∀ u ∈ Ioo 0 T, HasDerivAt v (a u) u)
    (h₀ : ‖v 0‖ ≤ B) (hb : ∀ u ∈ Ioo 0 T, ‖a u‖ ≤ C*(T-u)^(α-2)) :
    ‖y t - y s‖ ≤ travelCost T B C α * (T-s)^α := by
  have hi : Icc s t ⊆ Ico 0 T := fun _ hu => ⟨hs.trans hu.1,hu.2.trans_lt ht⟩
  have ho : Ioo s t ⊆ Ioo 0 T := fun _ hu => ⟨hs.trans_lt hu.1,hu.2.trans ht⟩
  let f := fun u => -(travelCost T B C α * (T-u)^α)
  let g := fun u => speedCost T B C α * (T-u)^(α-1)
  have hdf (u) (hu : u ∈ Ico 0 T) : HasDerivAt f (g u) u := by
    refine (((((hasDerivAt_id' u).const_sub T).rpow_const
      (p := α) (Or.inl (sub_pos.mpr hu.2).ne')).const_mul (travelCost T B C α)).neg).congr_deriv ?_
    unfold g travelCost
    have ha := hα.1
    field_simp
    <;> ring
  have hl := compare_speed (f := f) (g := g) (v := v) hst (hy.mono hi)
    (fun u hu => (hdf u (hi hu)).continuousAt.continuousWithinAt)
    (fun u hu => hdy u (ho hu)) (fun u hu => hdf u (Ioo_subset_Ico_self (ho hu)))
    (fun _ hu => speed_bound (Ioo_subset_Ico_self (ho hu)) hα.2 hC hv hdv h₀ hb)
  have hT := hs.trans_lt (hst.trans_lt ht)
  have hp := travelCost_pos hT ((norm_nonneg _).trans h₀) hC hα
  have hn : f t ≤ 0 := neg_nonpos.mpr (mul_nonneg hp.le (rpow_nonneg (sub_pos.mpr ht).le _))
  exact hl.trans (by unfold f at *; linarith only [hn])

end ColdSheet.Three.Approx
