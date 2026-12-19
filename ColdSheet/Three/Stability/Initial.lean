/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Stability.Contraction

/-! # Initial errors for the comparison interval -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Stability
open Sheet
variable {R X Y : Sheet} {T s ε e B : ℝ}

def earlyError (Y R : Sheet) (t : ℝ) (q : E) : ℝ :=
  max ‖Y.x t q - R.x t q‖ (max ‖Y.v t q - R.v t q‖ ‖A Y t q - A R t q‖)

lemma derivative_increment (hx : Regularity X (Icc 0 T)) (hy : Regularity Y (Icc 0 T))
    (hs : s ∈ Icc 0 T) (h : ∀ p, ‖A Y s p - A X s p‖ ≤ B) (p q : E) :
    ‖pair X Y s p q‖ ≤ B * td p q := by
  let f := Y.x s - X.x s
  have hp : Periodic3 f := by
    intro x y he
    have hu := (hy.1 s hs).1 x y he
    have hv := (hx.1 s hs).1 x y he
    change Y.x s x - x = Y.x s y - y at hu
    change X.x s x - x = X.x s y - y at hv
    simpa only [f,Pi.sub_apply,sub_sub_sub_cancel_right] using congrArg₂ (· - ·) hu hv
  have hd (p : E) : HasFDerivAt f (A Y s p - A X s p) p :=
    (hy.2.1 s hs p).hasFDerivAt.sub (hx.2.1 s hs p).hasFDerivAt
  rw [show pair X Y s p q = f p - f q by simp only [f,pair,Pi.sub_apply]; abel]
  refine Geometry.periodic_lip hp ?_ p q
  intro x y
  exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd z).differentiableAt) (fun z _ => by rw [(hd z).fderiv];exact h z)
    (mem_univ y) (mem_univ x)

lemma initial_errors (hx : Regularity X (Icc 0 T)) (hy : Regularity Y (Icc 0 T))
    (hs : s ∈ Icc 0 T) (he : e ∈ Ioc (0:ℝ) ε) (hB : B ∈ Ioc (0:ℝ) 1)
    (hsmall : 4*ε^(1/8:ℝ) ≤ B^2/32)
    (hx' : ∀ t ∈ Icc 0 s, ∀ q, earlyError X R t q ≤ e^(1/8:ℝ))
    (hy' : ∀ t ∈ Icc 0 s, ∀ q, earlyError Y R t q ≤ ε^(1/8:ℝ)) :
    (∀ t ∈ Icc 0 s, ∀ q, ‖Y.x t q - X.x t q‖ ≤ B) ∧
    (∀ p q, ‖pair X Y s p q‖ ≤ B/4 * td p q) ∧
    (∀ p q, ‖(Y.v s p - Y.v s q) - (X.v s p - X.v s q)‖ ≤ B^2/32) := by
  have heu := Real.rpow_le_rpow he.1.le he.2 (by norm_num : (0:ℝ) ≤ 1/8)
  have hB2 : B^2 ≤ B := by rw [sq]; exact mul_le_of_le_one_right hB.1.le hB.2
  have hh : 2 * ε^(1/8:ℝ) ≤ B/4 := by linarith [hB.1]
  have h1 (t) (ht : t ∈ Icc 0 s) (p) := max_le_iff.mp ((hx' t ht p).trans heu)
  have h2 (t) (ht : t ∈ Icc 0 s) (p) := max_le_iff.mp (hy' t ht p)
  have hs' := right_mem_Icc.mpr hs.1
  have h3 (p) := max_le_iff.mp (h1 s hs' p).2
  have h4 (p) := max_le_iff.mp (h2 s hs' p).2
  have hsub {G : Type} [NormedAddCommGroup G] {x y z : G}
      (h1 : ‖x - z‖ ≤ ε^(1/8:ℝ)) (h2 : ‖y - z‖ ≤ ε^(1/8:ℝ)) :
      ‖x - y‖ ≤ 2*ε^(1/8:ℝ) := by
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub x z y).trans
      (add_le_add h1 ((norm_sub_rev _ _).le.trans h2))
  refine ⟨fun t ht q => (hsub (h2 t ht q).1 (h1 t ht q).1).trans (by linarith [hB.1]),
    derivative_increment hx hy hs (fun p => (hsub (h4 p).2 (h3 p).2).trans hh),?_⟩
  intro p q
  rw [show (Y.v s p - Y.v s q) - (X.v s p - X.v s q) =
    (Y.v s p - X.v s p) - (Y.v s q - X.v s q) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add (hsub (h4 p).1 (h3 p).1)
    (hsub (h4 q).1 (h3 q).1)).trans (by linarith only [hsmall]))

lemma small_powers (A : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), let B := ε^(1/32:ℝ);
                         B ∈ Ioc (0:ℝ) 1 ∧ 4*ε^(1/8:ℝ) ≤ B^2/32 ∧ A*ε^(1/8:ℝ) ≤ B^2/32 := by
  let M := max 4 A
  have h0 : Tendsto (fun ε : ℝ => ε^(1/16:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const_nhds_zero
      (by norm_num)
  have hm : Tendsto (fun ε : ℝ => M*ε^(1/16:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul M
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hm.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/32))] with ε he hh
  have h1 : (ε^(1/32:ℝ))^2 = ε^(1/16:ℝ) := by
    rw [← Real.rpow_mul_natCast he.1.le]; norm_num
  have h2 : (ε^(1/16:ℝ))^2 = ε^(1/8:ℝ) := by
    rw [← Real.rpow_mul_natCast he.1.le]; norm_num
  have hb (x : ℝ) (hx : x ≤ M) : x*ε^(1/8:ℝ) ≤ (ε^(1/32:ℝ))^2/32 := by
    rw [h1,← h2,sq,← mul_assoc]
    have hp := Real.rpow_nonneg he.1.le (1/16)
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hx hp).trans hh.le) hp).trans_eq (by ring)
  exact ⟨⟨Real.rpow_pos_of_pos he.1 _,Real.rpow_le_one he.1.le he.2 (by norm_num)⟩,
    hb 4 (le_max_left _ _),hb A (le_max_right _ _)⟩

end ColdSheet.Three.Stability
