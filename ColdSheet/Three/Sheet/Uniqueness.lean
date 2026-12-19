/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Comparison
import ColdSheet.Three.Sheet.PostReady
import ColdSheet.Three.Sheet.InverseSquare
import ColdSheet.Three.Geometry.BallCount
import ColdSheet.Three.Kernel.Bounds

/-! # Uniqueness on the crossing window

Apply the pre-crossing estimate at every nonsingular time. At a later
time of agreement choose the competitor constants first, then the slope
of the exponent, and finally the length of the comparison interval. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

variable {K : Field} {Γ χ φ : Potential} {R X Y : Sheet} {w : Window}
    {T U a k η : ℝ}

private lemma small_weights (a D : ℝ) (hk : 0 < k) :
    ∀ᶠ u in 𝓝[>] a, u-a ≤ 1 ∧ D * Real.sqrt (u-a) ≤ 1/2 ∧ (u-a) ^ (1/4:ℝ) ≤ k⁻¹ := by
  have hs : Continuous (fun u => D * Real.sqrt (u-a)) :=
    continuous_const.mul (continuous_id.sub continuous_const).sqrt
  have hp : Continuous (fun u => (u-a) ^ (1/4:ℝ)) :=
    (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
  have hs' := (hs.continuousWithinAt (x := a) (s := Ioi a)).eventually
    (gt_mem_nhds (by norm_num : D * Real.sqrt (a-a) < 1/2))
  have hp' := (hp.continuousWithinAt (x := a) (s := Ioi a)).eventually
    (gt_mem_nhds (by rw [sub_self,Real.zero_rpow (by norm_num)]
                     exact inv_pos.mpr hk : (a-a) ^ (1/4:ℝ) < k⁻¹))
  filter_upwards [hs',hp',nhdsWithin_le_nhds (gt_mem_nhds (lt_add_one a))] with u h₁ h₂ h₃
  exact ⟨sub_le_iff_le_add'.mpr (le_of_lt h₃),le_of_lt h₁,le_of_lt h₂⟩

private lemma post_agreement (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hR : Lift (R.x w.τ)) (hRd : Differentiable ℝ (R.x w.τ)) (hRA : Continuous (A R w.τ))
    (hm : MapClass R X w T) (hstart : 0 ≤ w.start)
    (hw : w.η ≤ η) (hη : 0 < η) (hUT : U ≤ T)
    (hX : RegularSheet K φ X T) (hOX : Oscillation X w.τ T η)
    (hY : RegularSheet K φ Y U) (hOY : Oscillation Y w.τ U η)
    (ha : a ∈ Ico w.τ U) (he : ∀ z ∈ Icc 0 a, Y.x z = X.x z ∧ Y.v z = X.v z)
    (hsize : ∀ β B L k Z u, MapClass R Z (postWindow w η β B L a k) u →
      ∀ q, Integrable (invSq Z q) (windowMeasure (w.interval u)))
    (hlin : ∀ β ∈ Ioc (0:ℝ) (1/4), ∀ B F : ℝ, 0 < B → 0 < F → ∃ C : ℝ,
      0 < C ∧ ∀ k : ℝ, 0 < k → ∀ᶠ ε in 𝓝[>] (0:ℝ),
        LinearEstimate K χ R (postWindow w η β B F a k) ε C) :
    ∀ᶠ u in 𝓝[>] a, Y.x u = X.x u := by
  obtain ⟨β,B,L,hβ,hB,hL,hpost⟩ := post_pair hR hRd hRA hm hstart hw hη hUT hX hOX hY hOY ha he
  obtain ⟨C,hC,hlin⟩ := hlin β hβ B L hB hL
  obtain ⟨D,hD,hinc⟩ := pair_increment hX.2.1 hY.2.1 hUT
  let k := 20*C
  have hk : 0 < k := by unfold k; positivity
  let v := postWindow w η β B L a k
  have hsa : w.start ≤ a := by
    unfold Window.start
    linarith only [ha.1,ha.2,hUT,hm.1.2]
  have ha0 := hstart.trans hsa
  filter_upwards [hpost k hk,small_weights a D hk,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds ha.2)] with u hmix hsmall hau huU
  have hu : u ∈ Icc 0 U := ⟨ha0.trans (le_of_lt hau),le_of_lt huU⟩
  have hsub : v.interval u ⊆ Icc 0 U := Icc_subset_Icc hstart hu.2
  have hmx : MapClass R X v u := by
    have h := hmix 0 ⟨le_rfl,zero_le_one⟩
    rw [mix_zero] at h
    exact h
  have hmy : MapClass R Y v u := by
    have h := hmix 1 ⟨zero_le_one,le_rfl⟩
    rw [mix_one] at h
    exact h
  have hfar : Far X Y v.α a u := by
    refine far_of_linear hg hχ (softBounds hg hχ)
      (fun q => ae_restrict_of_ae_restrict_of_subset (hsub.trans (Icc_subset_Icc_right hUT)) (hX.2.2.2 q))
      (fun q => ae_restrict_of_ae_restrict_of_subset hsub (hY.2.2.2 q))
      hsa (fun z hz => (he z ⟨hstart.trans hz.1,hz.2⟩).1) (he _ ⟨hstart,hsa⟩).2
      hmix (fun q => ⟨hsize _ _ _ _ _ _ hmx q,hsize _ _ _ _ _ _ hmy q⟩) hC.le hβ.2
      (mul_inv_cancel₀ hk.ne').le hsmall.1 hsmall.2.2 ?_ (hlin k hk)
    exact fun _ ht z _ => (cut_decline β hk ht.1 z).le
  have hα (s : ℝ) (hs : s ∈ Icc a u) : v.α s ∈ Icc (0:ℝ) 1 := by
    have h := (hmx.2.2.2.2.2.2 s ⟨hsa.trans hs.1,hs.2⟩).1
    exact ⟨hmx.2.2.2.1.le.trans h.1,h.2.trans (hβ.2.trans (by norm_num))⟩
  have hrel := pair_zero_of_far (he a (right_mem_Icc.mpr ha0)).1 hα hD hsmall.1 hsmall.2.1
    (fun t ht r hr => hinc t ⟨ha0.trans ht.1,ht.2.trans hu.2⟩ r ⟨ha0.trans hr.1,hr.2⟩) hfar
  have hall : ∀ t ∈ Icc 0 u, ∀ p q, pair X Y t p q = 0 := by
    intro t ht p q
    rcases le_total a t with h | h
    · exact hrel t ⟨h,ht.2⟩ p q
    · rw [pair,(he t ⟨ht.1,h⟩).1,sub_self]
  exact (agree_of_pair hX hY (Icc_subset_Icc_right hUT hu) hu hall _ (right_mem_Icc.mpr hu.1)).1

/-- The application to A(ii) supplies the hypothesis from the uniform linear estimate of Section 6. The
fixed window and its margins are properties of the constructed reference.
No estimate or additional regularity is assumed for any competitor. -/
theorem unique_on_window (hg : IsGreen Γ K) (hχ : Mollifier χ) (hτ : 0 < tStar K φ)
    (hc : Classical K φ R (Ico 0 (tStar K φ))) (hi : Inputs R (tStar K φ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (X : Sheet) (T η : ℝ),
      w.τ = tStar K φ → 0 ≤ w.start → w.h ≤ 1 → (w.C₀ + 1)*w.h ≤ δ →
      w.η ≤ η → 3*η ≤ δ → 0 < η → Extension K φ X T → Oscillation X (tStar K φ) T η →
      MapClass R X w T →
      (∀ β ∈ Ioc (0:ℝ) (1/4), ∀ B F : ℝ, 0 < B → 0 < F → ∃ C : ℝ, 0 < C ∧
        ∀ a ∈ Ico w.τ T, ∀ k : ℝ, 0 < k → ∀ᶠ ε in 𝓝[>] (0:ℝ),
          LinearEstimate K χ R (postWindow w η β B F a k) ε C) →
      SheetUnique K φ X T η := by
  obtain ⟨δ,D,hδ,hD,hcount⟩ := Geometry.ball_count hτ hc hi
  refine ⟨δ,hδ,?_⟩
  intro w X T η hw hstart hh hC hη hη' hp hext hOX hm hlin
  have hX := hext.2.1
  have hR : Lift (R.x w.τ) := by rw [hw]; exact (Geometry.endpoint_periodic hτ hc hi).1
  have hRd : Differentiable ℝ (R.x w.τ) := by rw [hw]; exact hi.2.2.1
  have hRA : Continuous (A R w.τ) := by rw [hw]; exact (Geometry.endpoint_continuous hτ hi).1
  refine ⟨hOX,?_⟩
  intro U hU hUT Y hY hOY
  have hall : ∀ t ∈ Icc 0 U, Y.x t = X.x t ∧ Y.v t = X.v t := by
    refine agree_up_to hX hY hUT (right_mem_Icc.mpr hU) ?_
    intro a ha he hv
    rcases lt_or_ge a (tStar K φ) with hearly | hlate
    · exact agree_classical_right hg hext.1 hX hY hUT ha hearly (he _ (right_mem_Icc.mpr ha.1)) hv
    have ha' : a ∈ Ico w.τ U := ⟨hw.le.trans hlate,ha.2⟩
    have he' := agree_of_pair hX hY ⟨ha.1,ha.2.le.trans hUT⟩ ⟨ha.1,ha.2.le⟩
      (fun z hz p q => by rw [pair,he z hz,sub_self])
    rw [← hw] at hOX hOY
    refine post_agreement hg hχ hR hRd hRA hm hstart hη hp hUT hX hOX hY hOY ha' he' ?_ ?_
    · intro β B L k Z u hZ
      exact invSq_of_count hZ.1.1 hD.le hZ.2.1 (hcount (postWindow w η β B L a k) Z u hw hη' hC hh hZ)
    · intro β hβ B F hB hF
      obtain ⟨C,hC',h⟩ := hlin β hβ B F hB hF
      exact ⟨C,hC',h a ⟨ha'.1,ha.2.trans_le hUT⟩⟩
  exact fun t ht => (hall t ht).1

end ColdSheet.Three.Sheet
