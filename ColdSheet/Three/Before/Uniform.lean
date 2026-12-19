/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Endpoint
import ColdSheet.Three.Local.Defs

/-! # Uniform bounds for restart, given the endpoint estimates -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three
open BeforeTime
variable {K : Field} {φ : Potential} {X : Sheet} {T : ℝ}

private lemma bound_time {G : Type*} [NormedAddCommGroup G] {f : ℝ → G}
    (hT : 0 < T) (hc : ContinuousOn f (Ico 0 T))
    (hl : ∀ᶠ t in 𝓝[<] T, ‖f t-f T‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico 0 T, ‖f t‖ ≤ B := by
  obtain ⟨a,ha,h⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hT).mp hl
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (Icc_subset_Ico_right ha.2))
  refine ⟨max C (1+‖f T‖),le_trans (by positivity) (le_max_right _ _),fun t ht => ?_⟩
  rcases le_or_gt t a with hta|hta
  · exact (hC t ⟨ht.1,hta⟩).trans (le_max_left _ _)
  · exact (norm_le_norm_sub_add (f t) (f T)).trans
      ((add_le_add (h ⟨hta,ht.2⟩) le_rfl).trans (le_max_right _ _))

private lemma bound_holder {M : ℝ → E → Mat} {B : ℝ} (hT : 0 < T)
    (hc : ContinuousOn (Function.uncurry M) (Ico 0 T ×ˢ univ))
    (hl : HolderLimit M T (1/2)) (hB : 0 < B)
    (hh : ∀ t ∈ Ico 0 T, HolderBound (M t) (1/2) B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T, ∀ q, ‖M t q‖ ≤ C := by
  obtain ⟨A,hA,hA'⟩ := bound_time hT (cont_time hc 0)
    ((hl 1 one_pos).mono fun t ht => ht.1 0)
  refine ⟨B+A,add_nonneg hB.le hA,fun t ht q => ?_⟩
  exact (norm_le_norm_sub_add (M t q) (M t 0)).trans (add_le_add
    ((hh t ht q 0).trans (mul_le_of_le_one_right hB.le
      (Real.rpow_le_one (td_nonneg _ _) (td_le_one _ _) (by norm_num)))) (hA' t ht))

theorem uniformRegular_of_inputs (hT : 0 < T) (hX : Classical K φ X (Ico 0 T)) (hi : Inputs X T)
    (hj : ∃ j : ℝ, 0 < j ∧ ∀ t ∈ Ico 0 T, ∀ q, j ≤ J X t q) :
    UniformRegular X T := by
  obtain ⟨j,hj,hj'⟩ := hj
  have hβ : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨ha,hv,B,hB,hB'⟩ := hi.2.2.2.2 _ hβ
  obtain ⟨C,hC,hC'⟩ := bound_holder hT hX.1.continuous_A ha hB
    (fun t ht => (hB' t (Ico_subset_Icc_self ht)).1)
  obtain ⟨D,hD,hD'⟩ := bound_holder hT hX.1.continuous_DV hv hB
    (fun t ht => (hB' t (Ico_subset_Icc_self ht)).2)
  obtain ⟨R,hR,hR'⟩ := bound_time hT (cont_time hX.1.2.2.2.1.continuousOn 0)
    ((hi.2.1 0).2.eventually (by
      have h : ContinuousAt (fun v => ‖v-X.v T 0‖) (X.v T 0) :=
        (continuous_id.sub continuous_const).norm.continuousAt
      exact h.eventually (ge_mem_nhds (show ‖X.v T 0-X.v T 0‖ < 1 by simp))))
  have he (t : ℝ) (ht : t ∈ Ico 0 T) (q : E) : ‖X.v t q‖ ≤ D+R := by
    have h := periodic_lip (hX.1.2.1 t ht).2.1
      ((slice_smooth hX.1.2.2.2.1 ht).differentiable (by simp)) (hD' t ht) q 0
    exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (h.trans (mul_le_of_le_one_right hD (td_le_one _ _))) (hR' t ht))
  have hx (t : ℝ) (ht : t ∈ Ico 0 T) (q : E) : ‖X.x t q-q‖ ≤ (D+R)*T := by
    have h := (convex_Ico (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => X.x s q) (f' := fun s => X.v s q)
      (fun s hs => (hX.1.2.1 s hs).2.2 q) (fun s hs => he s hs q)
      (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,hT⟩) ht
    rw [hX.1.1.1,id_eq,sub_zero,Real.norm_of_nonneg ht.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2.le (add_nonneg hD hR))
  let M := B+C+(D+R)+(D+R)*T
  have hz := mul_nonneg (add_nonneg hD hR) hT.le
  have hm : B ≤ M := by unfold M; linarith only [hz,hC,hD,hR]
  refine ⟨M,1/2,j,hB.trans_le hm,hβ,hj,fun t ht => ⟨?_,?_,fun q => ?_⟩⟩
  · exact fun p q => ((hB' t (Ico_subset_Icc_self ht)).1 p q).trans
      (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (td_nonneg _ _) _))
  · exact fun p q => ((hB' t (Ico_subset_Icc_self ht)).2 p q).trans
      (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (td_nonneg _ _) _))
  · refine ⟨(hx t ht q).trans ?_,(he t ht q).trans ?_,(hC' t ht q).trans ?_,
      (hD' t ht q).trans ?_,hj' t ht q⟩ <;> unfold M <;> linarith only [hB,hC,hD,hR,hz]

end ColdSheet.Three
