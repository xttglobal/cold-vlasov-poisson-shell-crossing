/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.ChordInverse
import ColdSheet.Three.Geometry.Single

/-! # Linear approximation on a spatial cell for an arbitrary admissible sheet -/
noncomputable section
open Metric Set Filter
open scoped Topology
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window} {τ t s u δ r : ℝ}

lemma uniform_cont_A (hτ : 0 < τ) (hi : Inputs X τ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p q : E, ‖p-q‖ ≤ ρ → ‖A X τ p - A X τ q‖ ≤ δ := by
  obtain ⟨B,hB,h⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  have hlim : Tendsto (fun x : ℝ => B * x ^ ((1:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hc := tendsto_const_nhds (x := B) |>.mul
      (hlim.rpow_const_nhds_zero (by norm_num : 0 < (1:ℝ)/2))
    simpa using hc
  have ha : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,hρ'⟩ := (ha.and (hlim.eventually (gt_mem_nhds hδ))).exists
  refine ⟨ρ,hρ,fun p q hpq => ((h τ ⟨hτ.le,le_rfl⟩).1 p q).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (td_nonneg p q)
    ((td_le_norm_sub p q).trans hpq) (by norm_num : 0 ≤ (1:ℝ)/2)) hB.le).trans hρ'.le

lemma endpoint_lipschitz (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ M : ℝ, 0 < M ∧ (∀ p q, ‖X.x τ p - X.x τ q‖ ≤ M * ‖p-q‖) ∧
      (∀ p q, ‖X.v τ p - X.v τ q‖ ≤ M * ‖p-q‖) := by
  obtain ⟨L,hL⟩ := endpoint_lip hτ hi
  obtain ⟨B,hB⟩ := periodic_bounded (lift_deriv (endpoint_periodic hτ hc hi).1)
    (endpoint_continuous hτ hi).1
  have hb := (norm_nonneg _).trans (hB 0)
  refine ⟨B+L+1,by positivity,fun p q => ?_,fun p q => ?_⟩
  · exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hi.2.2.1 x) (fun x _ => (hB x).trans (by linarith only [L.coe_nonneg]))
      (mem_univ q) (mem_univ p)
  · have hh := hL.dist_le_mul p q
    rw [dist_eq_norm,dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hb]) (norm_nonneg _))

def gap (Y : Sheet) (s : ℝ) (p q : E) := Y.x s p - Y.x s q

lemma gap_close (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hw : w.τ = τ) (hy : MapClass X Y w t) (hsm : w.C₀ * w.h ≤ δ)
    (hs : s ∈ w.interval t) (p q : E) :
    ‖gap Y s p q - gap X τ p q‖ ≤ δ * ‖p-q‖ := by
  let g := Y.x s - X.x τ
  have hder (x : E) : HasFDerivAt g (A Y s x - A X τ x) x :=
    (hy.2.1.2.1 s hs x).hasFDerivAt.sub (hi.2.2.1 x).hasFDerivAt
  have he : gap Y s p q - gap X τ p q = g p - g q := by
    simp only [gap,g,Pi.sub_apply]
    abel
  rw [he]
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hder x).hasFDerivWithinAt)
    (fun x _ => (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((class_close hτ hc hi hw hy hs x).trans hsm)) (mem_univ q) (mem_univ p)

lemma td_gap (Y : Sheet) (s : ℝ) (p q : E) :
    td (gap Y s p q) 0 = td (Y.x s p) (Y.x s q) := by
  rw [← norm_wrap,sub_zero,gap,norm_wrap]

lemma td_gap_change {p q : E} {ρ : ℝ}
    (h : ‖gap Y s p q - gap X τ p q‖ ≤ ρ) :
    td (X.x τ p) (X.x τ q) ≤ td (Y.x s p) (Y.x s q) + ρ := by
  rw [← td_gap,← td_gap,add_comm]
  refine (td_triangle _ _ _).trans (add_le_add_left ?_ _)
  rw [td_comm]
  exact (td_le_norm_sub _ _).trans h

lemma gap_space (hy : MapClass X Y w t) (hs : s ∈ w.interval t)
    {p p' q p₀ : E} {L : Mat} (hp : ‖p-p₀‖ ≤ r) (hp' : ‖p'-p₀‖ ≤ r)
    (hA : ∀ x, ‖x-p₀‖ ≤ r → ‖A Y s x - L‖ ≤ δ) :
    ‖gap Y s p q - gap Y s p' q - L (p-p')‖ ≤ δ * ‖p-p'‖ := by
  let g := Y.x s - ⇑L
  have hd (x : E) : HasFDerivAt g (A Y s x - L) x :=
    (hy.2.1.2.1 s hs x).hasFDerivAt.sub L.hasFDerivAt
  have he : gap Y s p q - gap Y s p' q - L (p-p') = g p - g p' := by
    simp only [g,gap,Pi.sub_apply,map_sub]
    abel
  rw [he]
  exact (convex_closedBall p₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hd x).hasFDerivWithinAt)
    (fun x hx => hA x (by rwa [mem_closedBall,dist_eq_norm] at hx))
    (by rwa [mem_closedBall,dist_eq_norm]) (by rwa [mem_closedBall,dist_eq_norm])

lemma gap_time (hy : MapClass X Y w t) (hs : s ∈ w.interval t) (hu : u ∈ w.interval t)
    {p q W : E} (hr : 0 < r)
    (hV : ∀ a ∈ w.interval t, ‖Y.v a p - Y.v a q - r • W‖ ≤ δ * r) :
    ‖gap Y s p q - gap Y u p q - ((s-u)*r) • W‖ ≤ δ * |(s-u)*r| := by
  let f (a : ℝ) := gap Y a p q - a • (r • W)
  let f' (a : ℝ) := Y.v a p - Y.v a q - r • W
  have hder (a) (ha : a ∈ w.interval t) : HasDerivWithinAt f (f' a) (w.interval t) a := by
    have hlin := ((hasDerivAt_id' a).smul_const (r • W)).hasDerivWithinAt (s := w.interval t)
    rw [one_smul] at hlin
    have hx := (hy.2.1.1 a ha).2.2
    exact ((hx p).sub (hx q)).sub hlin
  have he : gap Y s p q - gap Y u p q - ((s-u)*r) • W = f s - f u := by
    simp only [f,mul_smul,sub_smul]
    abel
  rw [he,abs_mul,abs_of_pos hr,← Real.norm_eq_abs, mul_comm ‖s-u‖, ← mul_assoc]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hV hu hs

end ColdSheet.Three.Geometry
