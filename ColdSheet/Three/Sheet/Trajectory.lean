/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.ParticleForce
import ColdSheet.Three.Sheet.Barrier
import ColdSheet.Three.Sheet.ScalarIntegral

/-! # The particle barrier at fixed mesh and softening
No bounded-density requirement is imposed on the discrete particles.
The only integral used for the growth coefficient is along the sheet. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Sheet

variable {n : ℕ} {K : Field} {χ φ : Potential} {Y X : Sheet}
    {P : Particles n} {ε C D a I T t : ℝ}

lemma err_velocity (hn : 0 < n) (he : 0 < ε) (hC : 0 ≤ C)
    (hd : Differentiable ℝ (softened K χ ε))
    (hb : ∀ w, ‖fderiv ℝ (softened K χ ε) w‖ ≤ C / (ε + td w 0)^3)
    (hP : Lattice K χ ε φ P T) (hY : SoftSheet K χ ε φ Y T) (ht : t ∈ Icc 0 T)
    (q : E) (hq : q ∈ unitCell) (hi : ‖P.v 0 (cell hn q) - Y.v 0 q‖ ≤ a)
    (hD : 0 ≤ D) (hsmall : D ≤ ε/4)
    (hx : ∀ s ∈ Icc 0 t, ∀ p ∈ unitCell, ‖P.x s (cell hn p) - Y.x s p‖ ≤ D)
    (hlog : (∫ s in Icc 0 T, row ε Y q s) ≤ I) :
    ‖P.v t (cell hn q) - Y.v t q‖ ≤ a + (16*C*I) * D := by
  have deriv (s : ℝ) (hs : s ∈ Icc 0 T) :=
    ((hP (cell hn q)).2.2 s hs).2.fun_sub ((hY.2.2.2.2 s hs q).2)
  have h : ‖P.v t (cell hn q) - Y.v t q‖ ≤ a + (16*C*D) * ∫ s in Icc 0 T, row ε Y q s := by
    refine norm_le_integral_bound ht deriv hi (row_continuousOn he hY q)
      (row_nonneg he Y q) (by positivity) ?_
    intro s hs
    have hs' := Icc_subset_Icc_right ht.2 hs
    exact force_change hn he hC hd hb hsmall (P.x s) (soft_slice hY hs') (hx s hs)
      q hq (hY.2.2.2.2 s hs' q).1
  exact h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ 16*C*D)) a).trans_eq (by ring))

private lemma error_lip (hn : 0 < n) (hP : Lattice K χ ε φ P T)
    (hY : SoftSheet K χ ε φ Y T) :
    ∃ M : ℝ, ∀ q ∈ unitCell, ∀ r ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖(P.x t (cell hn q) - Y.x t q) - (P.x r (cell hn q) - Y.x r q)‖ ≤ M * |t-r| := by
  have hpc : ContinuousOn P.v (Icc 0 T) :=
    continuousOn_pi.mpr fun i s hs => ((hP i).2.2 s hs).2.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc
  obtain ⟨N,hN⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    (hY.2.2.2.1.continuousOn.mono (prod_mono_right (subset_univ _)))
  refine ⟨M+N,fun q hq r hr t ht => ?_⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :=
    ((hP (cell hn q)).2.2 s hs).1.fun_sub ((hY.2.1 s hs).2.2 q)
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) : ‖P.v s (cell hn q) - Y.v s q‖ ≤ M+N :=
    (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ _).trans (hM s hs))
      (hN (s,q) ⟨hs,unitCell_subset hq⟩))
  rw [← Real.norm_eq_abs]
  exact (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hr ht

theorem trajectory_bound (hn : 0 < n) (he : 0 < ε) (hC : 0 ≤ C)
    (hd : Differentiable ℝ (softened K χ ε))
    (hb : ∀ w, ‖fderiv ℝ (softened K χ ε) w‖ ≤ C / (ε + td w 0)^3)
    (hP : Lattice K χ ε φ P T) (hY : SoftSheet K χ ε φ Y T)
    (ha : 0 < a) (hI : 0 ≤ I)
    (hi : ∀ q ∈ unitCell, ‖P.x 0 (cell hn q) - Y.x 0 q‖ ≤ a ∧
      ‖P.v 0 (cell hn q) - Y.v 0 q‖ ≤ a)
    (hsmall : barrier a (16*C*I) (T+1) ≤ ε/4)
    (hlog : ∀ q, (∫ s in Icc 0 T, row ε Y q s) ≤ I) :
    ∀ t ∈ Icc 0 T, ∀ q ∈ unitCell, ‖P.x t (cell hn q) - Y.x t q‖ +
      ‖P.v t (cell hn q) - Y.v t q‖ ≤ ε/4 := by
  let x := fun q t => P.x t (cell hn q) - Y.x t q
  let v := fun q t => P.v t (cell hn q) - Y.v t q
  have hL : 0 ≤ 16*C*I := by positivity
  have hmono := barrier_mono ha.le hL
  have hv : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ∀ q ∈ unitCell, ‖x q s‖ ≤ barrier a (16*C*I) s) →
      ∀ q ∈ unitCell, ‖v q t‖ ≤ a + (16*C*I) * barrier a (16*C*I) t := by
    intro t ht hx q hq
    exact err_velocity hn he hC hd hb hP hY ht q hq (hi q hq).2 (by unfold barrier; positivity)
      ((hmono (ht.2.trans (le_add_of_nonneg_right zero_le_one))).trans hsmall)
      (fun s hs p hp => (hx s hs p hp).trans (hmono hs.2)) (hlog q)
  have h := barrier_bound ha hL (x := x) (v := v) (fun q hq => (hi q hq).1)
    (fun q _ t ht => ((hP (cell hn q)).2.2 t ht).1.fun_sub ((hY.2.1 t ht).2.2 q))
    (error_lip hn hP hY) hv
  exact fun t ht q hq => (h t ht q hq).trans hsmall

lemma initial_errors (hT : 0 ≤ T) (hX : RegularSheet K φ X T) :
    ∃ A : ℝ, 0 < A ∧ ∀ n (hn : 0 < n) ε (P : Particles n) (Y : Sheet),
      Lattice K χ ε φ P T → SoftSheet K χ ε φ Y T → ∀ q ∈ unitCell,
      ‖P.x 0 (cell hn q) - Y.x 0 q‖ ≤ A/n ∧ ‖P.v 0 (cell hn q) - Y.v 0 q‖ ≤ A/n := by
  obtain ⟨L,hL,hl⟩ := hX.2.1.2.2.2
  refine ⟨2 + 2*L,by positivity,?_⟩
  intro n hn ε P Y hP hY q hq
  have hclose := grid_close hn hq
  have h0 := left_mem_Icc.mpr hT
  have hv := hl 0 h0 0 h0 (grid (cell hn q)) q
  rw [sub_self,abs_zero,zero_add,hX.1.2] at hv
  rw [(hP _).1,(hP _).2.1,hY.1.1,hY.1.2,id_eq]
  refine ⟨hclose.trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (by positivity)), hv.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left ((td_le_norm_sub _ _).trans hclose) hL).trans ?_
  rw [← mul_div_assoc,mul_comm L]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

end ColdSheet.Three.Sheet
