/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.EarlyMotion
import ColdSheet.Three.Sheet.LogBarrier

/-! # Classical versus regular sheet, up to and including the first crossing -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

variable {K : Field} {Γ φ : Potential} {X Y : Sheet} {a u τ T U k : ℝ}

private lemma eventual_near (hX : Regularity X (Icc 0 T)) (ha : a ∈ Icc 0 T) (hk : 0 < k) :
    ∀ᶠ u in 𝓝[>] a, ∀ t ∈ Icc a u, t ≤ T → nearMap (X.x a) (X.x t) k := by
  obtain ⟨L,hL,h⟩ := motion hX
  have hc : Continuous (fun u => L * (u-a)) := by fun_prop
  have hl := (hc.continuousWithinAt (x := a) (s := Ioi a)).eventually
    (gt_mem_nhds (by simpa using hk : L * (a-a) < k))
  filter_upwards [hl] with u hu
  intro t ht htT q p
  apply ((h t ⟨ha.1.trans ht.1,htT⟩ a ha).1 q p).trans
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hL).trans (le_of_lt hu)) (td_nonneg _ _)

/-- A common nonsingular map at one time suffices for local continuation. -/
theorem agree_right (hg : IsGreen Γ K) (hX : RegularSheet K φ X T)
    (hY : RegularSheet K φ Y U) (hUT : U ≤ T) (ha : a ∈ Ico 0 U)
    (hx : Y.x a = X.x a) (hv : Y.v a = X.v a)
    (hk : 0 < k) (hk' : k ≤ 1) (hZ : ∀ q p, 2*k*td q p ≤ td (X.x a q) (X.x a p)) :
    ∀ᶠ u in 𝓝[>] a, Y.x u = X.x u := by
  obtain ⟨C,hC,hf⟩ := early_force hg hk hk' hZ
  have hc : Continuous (fun u => 2*C*(u-a)) := by fun_prop
  have hl := (hc.continuousWithinAt (x := a) (s := Ioi a)).eventually
    (gt_mem_nhds (by simpa using Real.log_pos (by norm_num : (1:ℝ) < 2) :
      2*C*(a-a) < Real.log 2))
  have haY := Ico_subset_Icc_self ha
  have haX := Icc_subset_Icc_right hUT haY
  filter_upwards [eventual_near hX.2.1 haX hk,eventual_near hY.2.1 haY hk,hl,
    self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds ha.2),
    nhdsWithin_le_nhds (gt_mem_nhds (lt_add_one a))] with u hnx hny hu hau huU hu1
  have hsubY : Icc a u ⊆ Icc 0 U := Icc_subset_Icc ha.1 (le_of_lt huU)
  have hsubX : Icc a u ⊆ Icc 0 T := hsubY.trans (Icc_subset_Icc_right hUT)
  apply sub_eq_zero.mp
  refine log_barrier (x := Y.x-X.x) (v := Y.v-X.v) (le_of_lt hau) hC hu
    (by rw [Pi.sub_apply,hx,sub_self]) ?_ ?_ ?_ ?_
  · intro t ht p q hpq
    have hh := (hY.2.1.1 t (hsubY ht)).1 p q hpq
    have hh' := (hX.2.1.1 t (hsubX ht)).1 p q hpq
    simp only [Pi.sub_apply]
    have h := congrArg₂ (· - ·) hh hh'
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h
    exact h
  · exact ((regularity_continuousOn_x hY.2.1).mono (prod_mono hsubY (subset_univ cube))).sub
      ((regularity_continuousOn_x hX.2.1).mono (prod_mono hsubX (subset_univ cube)))
  · intro q t ht
    exact (((hY.2.1.1 t (hsubY ht)).2.2 q).mono hsubY).fun_sub
      (((hX.2.1.1 t (hsubX ht)).2.2 q).mono hsubX)
  · intro n t ht D hD hsup q
    refine (velocity_bound hX hY ha.1 ht.1 (hsubY ht).2 hUT hv q ?_).trans
      (mul_le_of_le_one_right (by have := Limit.scale_pos n; positivity) ?_)
    · intro s hs hix hiy
      have hs' := Icc_subset_Icc_right ht.2 hs
      have hnear := hny s hs' (hsubY hs').2
      rw [hx] at hnear
      exact hf _ _ (hnx s hs' (hsubX hs').2) hnear D hD (hsup s hs) q hix hiy n
    · linarith only [ht.2,show u < a+1 from hu1]

theorem agree_up_to (hX : RegularSheet K φ X T) (hY : RegularSheet K φ Y U)
    (hUT : U ≤ T) (hu : u ∈ Icc 0 U)
    (hext : ∀ a ∈ Ico 0 u, (∀ t ∈ Icc 0 a, Y.x t = X.x t) → Y.v a = X.v a →
      ∀ᶠ b in 𝓝[>] a, Y.x b = X.x b) :
    ∀ t ∈ Icc 0 u, Y.x t = X.x t ∧ Y.v t = X.v t := by
  let S := {t | Y.x t = X.x t}
  have hS : IsClosed (S ∩ Icc 0 u) := by
    rw [inter_comm]
    have hc {Z : Sheet} {V : ℝ} (hz : RegularSheet K φ Z V) : ContinuousOn Z.x (Icc 0 V) :=
      continuousOn_pi.mpr fun q t ht => ((hz.2.1.1 t ht).2.2 q).continuousWithinAt
    exact isClosed_Icc.isClosed_eq ((hc hY).mono (Icc_subset_Icc_right hu.2))
      ((hc hX).mono (Icc_subset_Icc_right (hu.2.trans hUT)))
  have hag (s : ℝ) (hs : s ∈ Icc 0 U) (he : Icc 0 s ⊆ S) :=
    agree_of_pair hX hY (Icc_subset_Icc_right hUT hs) hs (by
      intro t ht p q
      rw [pair,show Y.x t = X.x t from he ht,sub_self])
  refine hag u hu (hS.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (hY.1.1.trans hX.1.1.symm) ?_)
  intro a ha he
  exact hext a ha (fun _ ht => he ht)
    (hag a ⟨ha.1,ha.2.le.trans hu.2⟩ he a (right_mem_Icc.mpr ha.1)).2

theorem agree_classical_right (hg : IsGreen Γ K) (hc : Classical K φ X (Ico 0 τ))
    (hX : RegularSheet K φ X T) (hY : RegularSheet K φ Y U) (hUT : U ≤ T)
    (ha : a ∈ Ico 0 U) (haτ : a < τ) (hx : Y.x a = X.x a) (hv : Y.v a = X.v a) :
    ∀ᶠ b in 𝓝[>] a, Y.x b = X.x b := by
  have ht : a ∈ Ico 0 τ := ⟨ha.1,haτ⟩
  obtain ⟨k,hk,hk',hZ⟩ := positive_lower (hc.1.2.1 a ht).1
    (Geometry.smooth_slice hc ht) (hc.2 a ht)
  exact agree_right hg hX hY hUT ha hx hv hk hk' hZ

theorem before_agreement (hg : IsGreen Γ K) (hc : Classical K φ X (Ico 0 τ))
    (hX : RegularSheet K φ X T) (hY : RegularSheet K φ Y U) (hUT : U ≤ T)
    (hu : u ∈ Icc 0 U) (huτ : u ≤ τ) :
    ∀ t ∈ Icc 0 u, Y.x t = X.x t ∧ Y.v t = X.v t :=
  agree_up_to hX hY hUT hu fun a ha he hv => agree_classical_right hg hc hX hY hUT
    ⟨ha.1,ha.2.trans_le hu.2⟩ (ha.2.trans_le huτ) (he a (right_mem_Icc.mpr ha.1)) hv

end ColdSheet.Three.Sheet
