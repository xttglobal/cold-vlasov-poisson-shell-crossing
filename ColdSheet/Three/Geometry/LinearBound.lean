/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.LinearBasic
import ColdSheet.Three.Geometry.Single
import ColdSheet.Three.Geometry.Distance

/-! # The bounded Lipschitz part of the force derivative -/
noncomputable section
open MeasureTheory Set
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ φ : Potential} {X Y : Sheet} {U : ℝ → Field}
  {w : Window} {f : ℝ → ℝ} {τ t ε b B B' C M : ℝ}

lemma class_lip (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ →
      w.C₀ * w.h ≤ 1 → MapClass X Y w t → ∀ s ∈ w.interval t, ∀ p q,
        td (Y.x s p) (Y.x s q) ≤ M * td p q := by
  obtain ⟨R,hR,hbound⟩ := endpoint_bound hτ hi
  obtain ⟨u,hu,hcl⟩ := (hbound.and (uniform_A hi 1 one_pos)).exists
  refine ⟨R+2,by positivity, fun w Y t hw hsm hy s hs => lift_td_lip (hy.2.1.1 s hs).1 ?_⟩
  have hb (q) : ‖A Y s q‖ ≤ R + 2 := by
    have h₁ := (class_close hτ hc hi hw hy hs q).trans hsm
    have h₂ := norm_sub_norm_le (A X τ q) (A X u q)
    rw [norm_sub_rev] at h₂
    linarith only [hu q,hcl q,h₁,h₂,norm_nonneg (Y.x s q - X.x τ q),
      norm_sub_norm_le (A Y s q) (A X τ q)]
  exact fun p q => (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hy.2.1.2.1 s hs x) (fun x _ => hb x) (mem_univ q) (mem_univ p)

lemma td_sub_right (x y z : E) : td (x-z) (y-z) = td x y := by
  rw [← norm_wrap, sub_sub_sub_cancel_right,norm_wrap]

lemma op_diff {L L' : Mat} {a a' u : E} {d : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hL : ‖L‖ ≤ C) (hL' : ‖L-L'‖ ≤ C * M * d)
    (ha : ‖a-a'‖ ≤ B * d) (hu : ‖a'-u‖ ≤ B) :
    ‖L (a-u) - L' (a'-u)‖ ≤ C * (1 + M) * B * d := by
  have he : L (a-u) - L' (a'-u) = L (a-a') + (L-L') (a'-u) := by
    rw [ContinuousLinearMap.sub_apply, map_sub L a a',map_sub L a u,map_sub L a' u]
    abel
  rw [he]
  calc
    _ ≤ ‖L‖ * ‖a-a'‖ + ‖L-L'‖ * ‖a'-u‖ :=
      (norm_add_le _ _).trans (add_le_add (L.le_opNorm _) ((L-L').le_opNorm _))
    _ ≤ C * (B*d) + C * M * d * B := add_le_add
      (mul_le_mul hL ha (norm_nonneg _) hC) (mul_le_mul hL' hu (norm_nonneg _) (by positivity))
    _ = _ := by ring

lemma slice_diff {D : E → Mat} (hp : Periodic3 D) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hsize : ∀ x, ‖D x‖ ≤ C) (hlip : ∀ x y, ‖D x - D y‖ ≤ C * ‖x-y‖)
    {F V : Field} {α : ℝ} (ha : α ∈ Icc (0 : ℝ) 1)
    (hF : ∀ p q, td (F p) (F q) ≤ M * td p q) (hB : 0 ≤ B) (hV : HolderBound V α B)
    (p q u : E) :
    ‖D (F p - F u) (V p - V u) - D (F q - F u) (V q - V u)‖ ≤
      C * (1 + M) * B * td p q ^ α := by
  refine op_diff hC hM (Real.rpow_nonneg (td_nonneg _ _) _) (hsize _) ?_ (hV p q) ?_
  · refine (periodic_lip hp hlip _ _).trans ?_
    rw [td_sub_right,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hF p q).trans (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one (td_nonneg p q) (td_le_one p q) ha.2) hM)) hC
  · exact (hV q u).trans (mul_le_of_le_one_right hB
      (Real.rpow_le_one (td_nonneg _ _) (td_le_one _ _) ha.1))

theorem lin_lip (h : LinearData K χ X Y U w f t ε b B B') {D : E → Mat}
    (hd : Continuous D) (hp : Periodic3 D) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hsize : ∀ x, ‖D x‖ ≤ C) (hlip : ∀ x y, ‖D x - D y‖ ≤ C * ‖x-y‖)
    (hF : ∀ s ∈ w.interval t, ∀ p q, td (Y.x s p) (Y.x s q) ≤ M * td p q) (p q : E) :
    ‖lin D Y U w t f p - lin D Y U w t f q‖ ≤
      C * (1 + M) * B * powerWeight w t f (td p q) * w.h := by
  have hdata := h
  obtain ⟨_,_,hB,_,hy,_,_,hu,_⟩ := hdata
  have hP := powerWeight_nonneg w t f (td_nonneg p q)
  refine lin_difference h hd (by positivity) fun s hs u => ?_
  have hα := (hy.2.2.2.2.2.2 s hs).1
  have ha : w.α s ∈ Icc (0:ℝ) 1 :=
    ⟨hy.2.2.2.1.le.trans hα.1,hα.2.trans (hy.2.2.2.2.1.le.trans (by norm_num))⟩
  have hb := slice_diff hp hC hM hsize hlip ha (hF s hs) hB (hu s hs).1 p q u
  simp only [linearTerm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg (f s))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weight_bound h (td_nonneg p q) (td_le_one p q) hs)
    (by positivity)

end ColdSheet.Three.Geometry
