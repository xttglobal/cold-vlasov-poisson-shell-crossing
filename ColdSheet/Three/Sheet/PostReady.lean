/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.PostWindow

/-! # The class conditions of a regular competitor at the last agreement
Only the Hölder constants and the acceleration bound depend on the
competitor. Choose them before choosing the rate of exponent decrease. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

variable {K : Field} {φ : Potential} {R X Y : Sheet} {w : Window}
    {T U a u k η β B L : ℝ}

lemma slope_small (a L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝[>] a, L*(u-a) ≤ δ := by
  have hc : Continuous (fun u => L * (u-a)) := by fun_prop
  exact ((hc.continuousWithinAt (x := a) (s := Ioi a)).eventually
    (gt_mem_nhds (by simpa using hδ : L*(a-a) < δ))).mono fun _ h => le_of_lt h

private lemma post_ready (hR : Lift (R.x w.τ)) (hRd : Differentiable ℝ (R.x w.τ))
    (hRA : Continuous (A R w.τ)) (hm : MapClass R X w T) (hstart : 0 ≤ w.start)
    (hw : w.η ≤ η) (hη : 0 < η) (hUT : U ≤ T)
    (hY : RegularSheet K φ Y U) (hOY : Oscillation Y w.τ U η)
    (ha : a ∈ Ico w.τ U) (he : ∀ z ∈ Icc 0 a, Y.x z = X.x z ∧ Y.v z = X.v z) :
    ∃ β₀ B₀ L₀ : ℝ, 0 < β₀ ∧ 0 ≤ B₀ ∧ 0 ≤ L₀ ∧
    ∀ β ∈ Ioc (0:ℝ) (1/4), β ≤ β₀ → ∀ B L : ℝ, B₀ ≤ B → L₀ ≤ L →
      ∀ k : ℝ, 0 < k → ∀ᶠ u in 𝓝[>] a, MapClass R Y (postWindow w η β B L a k) u := by
  obtain ⟨β₀,B₀,hβ₀,hB₀,hbound⟩ := hY.2.2.1
  obtain ⟨L₀,hL₀,hmove⟩ := motion hY.2.1
  have hh : 0 < w.h := by linarith only [ha.1,ha.2,hUT,hm.1.2]
  have hsa : w.start ≤ a := by unfold Window.start; linarith only [hh,ha.1]
  refine ⟨β₀,B₀,L₀,hβ₀,hB₀,hL₀,?_⟩
  intro β hβ hβ' B L hB hL k hk
  have hDv := dv_after hm hw hη hOY ha hstart hsa hUT (fun s hs => (he s hs).2)
  filter_upwards [hDv,slope_small a L₀ (half_pos hh),slope_small a k (half_pos hβ.1),
    self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds ha.2)] with u hv hl hs hau huU
  have hau' : a ≤ u := le_of_lt hau
  have huU' : u ≤ U := le_of_lt huU
  have hsub : w.interval u ⊆ Icc 0 U := Icc_subset_Icc hstart huU'
  have hα (t : ℝ) (ht : t ∈ w.interval u) := decline_mem hk.le hs hau' ht.2
  have herr := errors_after hR hRd hRA hm hstart hsa (ha.2.le.trans hUT) hau'
    (fun z hz => (he z hz).1) hL₀ hl
    (fun t ht s hs q => ⟨(hmove t (hsub ht) s (hsub hs)).2.2.1 q,
      (hmove t (hsub ht) s (hsub hs)).2.1 q⟩)
  refine ⟨⟨hsa.trans hau',huU'.trans (hUT.trans hm.1.2)⟩,regularity_mono hY.2.1 hsub,
    (decline_antitone β a hk.le).antitoneOn _,half_pos hβ.1,
    hβ.2.trans_lt (by norm_num : (1:ℝ)/4 < 1/2),?_,?_⟩
  · intro q
    have he' : A Y w.start = A X w.start := by unfold A; rw [(he _ ⟨hstart,hsa⟩).1]
    change ‖A Y w.start q - A R w.start q‖ ≤ w.cStar*w.h
    rw [he']
    exact hm.2.2.2.2.2.1 q
  intro t ht
  refine ⟨hα t ht,herr t ht,hv t ht,?_,?_⟩
  · intro p q
    have htol : 0 ≤ decline β a k t := (half_pos hβ.1).le.trans (hα t ht).1
    exact (hbound t (hsub ht) p q).trans (mul_le_mul hB
      (Real.rpow_le_rpow_of_exponent_ge' (td_nonneg _ _) (td_le_one _ _) htol
        ((hα t ht).2.trans hβ')) (Real.rpow_nonneg (td_nonneg _ _) _) (hB₀.trans hB))
  · intro z hz q
    exact ((hmove t (hsub ht) z (hsub hz)).2.2.2 q).trans
      (mul_le_mul_of_nonneg_right hL (abs_nonneg _))

theorem post_pair (hR : Lift (R.x w.τ)) (hRd : Differentiable ℝ (R.x w.τ))
    (hRA : Continuous (A R w.τ)) (hm : MapClass R X w T) (hstart : 0 ≤ w.start)
    (hw : w.η ≤ η) (hη : 0 < η) (hUT : U ≤ T)
    (hX : RegularSheet K φ X T) (hOX : Oscillation X w.τ T η)
    (hY : RegularSheet K φ Y U) (hOY : Oscillation Y w.τ U η)
    (ha : a ∈ Ico w.τ U) (he : ∀ z ∈ Icc 0 a, Y.x z = X.x z ∧ Y.v z = X.v z) :
    ∃ β B L : ℝ, β ∈ Ioc (0:ℝ) (1/4) ∧ 0 < B ∧ 0 < L ∧
      ∀ k : ℝ, 0 < k → ∀ᶠ u in 𝓝[>] a, ∀ l ∈ Icc (0:ℝ) 1,
        MapClass R (mix X Y l) (postWindow w η β B L a k) u := by
  obtain ⟨b₁,D₁,M₁,hb₁,hD₁,hM₁,h₁⟩ := post_ready hR hRd hRA hm hstart hw hη le_rfl
    hX hOX (show a ∈ Ico w.τ T from ⟨ha.1,ha.2.trans_le hUT⟩) (fun _ _ => ⟨rfl,rfl⟩)
  obtain ⟨b₂,D₂,M₂,hb₂,hD₂,hM₂,h₂⟩ := post_ready hR hRd hRA hm hstart hw hη hUT hY hOY ha he
  let b := min (1/4) (min b₁ b₂)
  have hb : b ∈ Ioc (0:ℝ) (1/4) := ⟨lt_min (by norm_num) (lt_min hb₁ hb₂),min_le_left _ _⟩
  let D := D₁ + D₂ + 1
  let M := M₁ + M₂ + 1
  refine ⟨b,D,M,hb,by unfold D; positivity,by unfold M; positivity,?_⟩
  intro k hk
  have hm₁ := h₁ b hb ((min_le_right _ _).trans (min_le_left _ _)) D M
    (by unfold D; linarith only [hD₂]) (by unfold M; linarith only [hM₂]) k hk
  have hm₂ := h₂ b hb ((min_le_right _ _).trans (min_le_right _ _)) D M
    (by unfold D; linarith only [hD₁]) (by unfold M; linarith only [hM₁]) k hk
  filter_upwards [hm₁,hm₂] with u hu₁ hu₂
  exact fun _ hl => mapClass_mix hR hRd hRA hu₁ hu₂ hl

end ColdSheet.Three.Sheet
