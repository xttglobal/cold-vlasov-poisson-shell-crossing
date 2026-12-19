/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Contact
import ColdSheet.Three.Edge.Start

/-! # Joint control of the coefficients at two times -/
noncomputable section
open Set Metric Filter
namespace ColdSheet.Three.Geometry.Paired

variable {K : Field} {φ : Potential} {X Y : Sheet} {τ t : ℝ} {w : Window}

/-- Unlike the single-slice estimate, the two gradient arguments below
may belong to distinct times. The same compact neighbourhood works. -/
theorem recover_joint (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ),
      w.τ = τ → w.C₀*w.h ≤ δ → MapClass X Y w t → ∀ s ∈ w.interval t,
      (∀ p, (jac (A Y s p) = 0 → fderiv ℝ jac (A Y s p) ≠ 0) ∧ ‖recover (A Y s p)‖ ≤ C) ∧
      (∀ a ∈ w.interval t, ∀ p q, ‖recover (A Y s p) - recover (A Y a q)‖ ≤ C * ‖A Y s p - A Y a q‖) := by
  let S := A X τ '' cube
  let U := {L : Mat | jac L ≠ 0 ∨ fderiv ℝ jac L ≠ 0}
  have hu : IsOpen U := (isOpen_ne_fun jac_smooth.continuous continuous_const).union
    (isOpen_ne_fun (jac_smooth.continuous_fderiv (by simp)) continuous_const)
  obtain ⟨c,hc0,hfall⟩ := endpoint_fall hτ hc hi
  have hsub : S ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    by_cases hj : J X τ q = 0
    · refine Or.inr fun he => ?_
      have hneg := (hfall q hj).trans_lt (neg_neg_of_pos hc0)
      rw [he,zero_apply] at hneg
      exact lt_irrefl _ hneg
    exact Or.inl hj
  obtain ⟨B,_,hB⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  have hA := continuous_of_holder (by norm_num) (hB τ ⟨hτ.le,le_rfl⟩).1
  have hs : IsCompact S := isCompact_cube.image hA
  obtain ⟨δ,hδ,hδ'⟩ := hs.exists_cthickening_subset_open hu hsub
  have hp (L) (hL : L ∈ cthickening δ S) (hj : jac L = 0) : fderiv ℝ jac L ≠ 0 :=
    Or.resolve_left (hδ' hL) (not_not.mpr hj)
  have hlip : LocallyLipschitzOn (cthickening δ S) recover := by
    intro L hL
    obtain ⟨C,T,hT,h⟩ := (recover_smooth (hp L hL)).exists_lipschitzOnWith
    exact ⟨C,T,mem_nhdsWithin_of_mem_nhds hT,h⟩
  have hd : IsCompact (cthickening δ S) := hs.cthickening
  obtain ⟨M,hM⟩ := hd.exists_bound_of_continuousOn hlip.continuousOn
  obtain ⟨N,hN⟩ := hlip.exists_lipschitzOnWith_of_compact hd
  refine ⟨δ,max M (N+1),hδ,lt_max_of_lt_right (by positivity),?_⟩
  intro w Y t hw hsm hy s hmem
  have ha (s) (hmem : s ∈ w.interval t) (p) : A Y s p ∈ cthickening δ S := by
    have hsp : A X τ p ∈ S :=
      ⟨rep (proj p),rep_mem _,lift_deriv (endpoint_periodic hτ hc hi).1 _ _ (proj_rep (proj p))⟩
    refine mem_cthickening_of_dist_le _ _ _ _ hsp ?_
    rw [dist_eq_norm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans ((class_close hτ hc hi hw hy hmem p).trans hsm)
  refine ⟨fun p => ⟨hp _ (ha s hmem p),(hM _ (ha s hmem p)).trans (le_max_left _ _)⟩,fun a hma p q => ?_⟩
  have hn := hN.dist_le_mul _ (ha s hmem p) _ (ha a hma q)
  rw [dist_eq_norm,dist_eq_norm] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) (norm_nonneg _))

def Regular (Y : Sheet) (w : Window) (t N : ℝ) : Prop :=
  ∀ s ∈ w.interval t,
    (∀ u, (jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0) ∧
      ‖A Y s u‖ ≤ N ∧ ‖contact (A Y s u)‖ ≤ N) ∧
    (∀ p q, ‖Y.x s p-Y.x s q‖ ≤ N*‖p-q‖) ∧
    (∀ p q, ‖Y.v s p-Y.v s q‖ ≤ N*td p q) ∧
    ∀ a ∈ w.interval t, ∀ u v,
      ‖A Y s u-A Y a u‖ ≤ N*|s-a| ∧
      ‖contact (A Y s u)-contact (A Y a v)‖ ≤ N*‖A Y s u-A Y a v‖

lemma uniform_regular (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ),
    w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → MapClass X Y w t → Regular Y w t N := by
  obtain ⟨δ,C,hδ,hC,hr⟩ := recover_joint hτ hc hi
  obtain ⟨M,hM,hg⟩ := class_gradient hτ hc hi
  obtain ⟨L,hL,hv⟩ := edge_velocity hτ hc hi
  let N := max C (max M L)
  have h₁ : C ≤ N := le_max_left _ _
  have h₂ : M ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : L ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hN := hC.trans_le h₁
  refine ⟨min δ 1,N,by positivity,hN,?_⟩
  intro w Y t hw hη hsm hy s hs
  have ha := hr w Y t hw (le_min_iff.mp hsm).1 hy s hs
  have hb (u) := ((hg w Y t hw (le_min_iff.mp hsm).2 hy s hs).1 u).trans h₂
  have hl (s) (hs : s ∈ w.interval t) (p q) := (hv w Y t hw (le_min_iff.mp hη).2 hy s hs p q).trans
    (mul_le_mul_of_nonneg_right h₃ (td_nonneg p q))
  refine ⟨fun u => ⟨(ha.1 u).1,hb u,contact_norm ((ha.1 u).2.trans h₁)⟩,?_,hl s hs,?_⟩
  · exact fun p q => (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hy.2.1.2.1 s hs x) (fun x _ => hb x) (mem_univ q) (mem_univ p)
  intro a hma u v
  constructor
  · have hstep := gradient_step (X := Y) (W := fun _ => 0) (convex_Icc _ _) hma hs
      (fun r hr => (hy.2.1.1 r hr).2.2) (hy.2.1.2.1 a hma) (hy.2.1.2.1 s hs)
      (differentiable_const _) hN.le
      (fun r hr p q => by
        simpa only [Pi.sub_apply,sub_zero] using
          ((hl r hr p q).trans (mul_le_mul_of_nonneg_left (td_le_norm_sub p q) hN.le))) u
    rw [fderiv_const_apply] at hstep
    have hz : (s-a) • (0 : Mat) = 0 := by ext x; simp
    rw [hz, sub_zero, Real.norm_eq_abs] at hstep
    exact hstep
  · have hd := (ha.2 a hma u v).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    have he : ‖((0,0,1) : DataSpace)‖ = 1 := by simp [Prod.norm_def]
    exact ((recover (A Y s u)-recover (A Y a v)).le_of_opNorm_le hd (0,0,1)).trans_eq
      (by rw [he,mul_one])

end ColdSheet.Three.Geometry.Paired
