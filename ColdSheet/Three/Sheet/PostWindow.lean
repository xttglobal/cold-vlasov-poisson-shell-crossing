/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Mixture
import ColdSheet.Three.Sheet.EarlyAgreement
import ColdSheet.Three.Sheet.WindowData

/-! # The competitor window after first crossing
Keep the original starting time. Freeze the exponent up to the time of
agreement and decrease it at a fixed speed on the remaining short interval. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

def decline (β a k t : ℝ) := β - k * (max t a - a)

def postWindow (w : Window) (η β B F a k : ℝ) : Window :=
  { w with
    η := 3*η
    C₀ := w.C₀ + 1
    BStar := B
    BF := F
    aMin := β/2
    aMax := β
    α := decline β a k }

variable {K : Field} {φ : Potential} {R X Y : Sheet} {w : Window}
    {T U a u k η β B L : ℝ}

lemma cut_decline (β : ℝ) (hk : 0 < k) {t : ℝ} (ha : a ≤ t) (z : ℝ) :
    cut t a z = k⁻¹ * (decline β a k z - decline β a k t) := by
  unfold cut decline
  rw [max_eq_left ha,inv_mul_eq_div,eq_div_iff hk.ne']
  rcases le_total z a with h | h
  · rw [max_eq_right h,min_eq_right (sub_le_sub_left h _)]
    ring
  · rw [max_eq_left h,min_eq_left (sub_le_sub_left h _)]
    ring

lemma decline_antitone (β a : ℝ) (hk : 0 ≤ k) : Antitone (decline β a k) := by
  intro x y hxy
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (max_le_max hxy (le_refl a)) a) hk) β

lemma decline_mem (hk : 0 ≤ k) (hsmall : k * (u-a) ≤ β/2)
    (hau : a ≤ u) {t : ℝ} (htu : t ≤ u) : decline β a k t ∈ Icc (β/2) β := by
  refine ⟨le_trans ?_ (decline_antitone β a hk htu),sub_le_self _ (mul_nonneg hk
    (sub_nonneg.mpr (le_max_right _ _)))⟩
  rw [decline,max_eq_left hau]
  linarith only [hsmall]

lemma dv_after (hm : MapClass R X w T) (hw : w.η ≤ η)
    (hη : 0 < η) (hY : Oscillation Y w.τ U η) (ha : a ∈ Ico w.τ U)
    (hstart : 0 ≤ w.start) (hsa : w.start ≤ a) (hUT : U ≤ T)
    (he : ∀ s ∈ Icc 0 a, Y.v s = X.v s) :
    ∀ᶠ u in 𝓝[>] a, ∀ t ∈ w.interval u, ∀ᵐ q ∂dq, ‖DV Y t q - DV R w.τ q‖ ≤ 3*η := by
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hY a ha η hη)
  have hτ (s : ℝ) (hs : s ∈ Icc w.start a) :
      ∀ᵐ q ∂dq, ‖DV Y s q - DV R w.τ q‖ ≤ η := by
    have hs' : s ∈ w.interval T := ⟨hs.1,hs.2.trans (ha.2.le.trans hUT)⟩
    have hD : DV Y s = DV X s := by unfold DV; rw [he s ⟨hstart.trans hs.1,hs.2⟩]
    rw [hD]
    exact (hm.2.2.2.2.2.2 s hs').2.2.1.mono fun _ h => h.trans hw
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hb)] with u hu
  intro t ht
  rcases le_or_gt t a with h | h
  · exact (hτ t ⟨ht.1,h⟩).mono fun _ hh => hh.trans (by linarith)
  have hv : ∀ᵐ q ∂dq, ‖DV Y t q - DV Y a q‖ ≤ η + η :=
    hb' (show t ∈ Ioc a b from ⟨h,ht.2.trans (le_of_lt hu)⟩)
  filter_upwards [hv,hτ a ⟨hsa,le_rfl⟩] with q hq hq'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (DV Y a q) _).trans
    ((add_le_add hq hq').trans_eq (by ring))

lemma errors_after (hR : Lift (R.x w.τ)) (hRd : Differentiable ℝ (R.x w.τ))
    (hRA : Continuous (A R w.τ)) (hm : MapClass R X w T)
    (hstart : 0 ≤ w.start) (hsa : w.start ≤ a) (haT : a ≤ T) (hau : a ≤ u)
    (he : ∀ s ∈ Icc 0 a, Y.x s = X.x s) (hL : 0 ≤ L)
    (hsmall : L * (u-a) ≤ w.h/2)
    (hmove : ∀ t ∈ w.interval u, ∀ s ∈ w.interval u, ∀ q,
      ‖Y.x t q - Y.x s q‖ ≤ L * |t-s| ∧ ‖A Y t q - A Y s q‖ ≤ L * |t-s|) :
    ∀ t ∈ w.interval u, (⨆ q, ‖Y.x t q-R.x w.τ q‖) + (⨆ q, ‖A Y t q-A R w.τ q‖)
      ≤ (w.C₀+1)*w.h := by
  intro t ht
  apply two_sup_le
  intro p q
  let s := min t a
  have hs : s ∈ Icc w.start a := ⟨le_min ht.1 hsa,min_le_right _ _⟩
  have hs' : s ∈ w.interval u := ⟨hs.1,hs.2.trans hau⟩
  have hc := class_errors hR hRd hRA hm (show s ∈ w.interval T from ⟨hs.1,hs.2.trans haT⟩) p q
  rw [← he s ⟨hstart.trans hs.1,hs.2⟩,A,← he s ⟨hstart.trans hs.1,hs.2⟩] at hc
  have hl : L * |t-s| ≤ w.h/2 := by
    apply le_trans _ hsmall
    apply mul_le_mul_of_nonneg_left _ hL
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases le_total t a with h | h
    · rw [show s = t from min_eq_left h,sub_self]
      exact sub_nonneg.mpr hau
    · rw [show s = a from min_eq_right h]
      exact sub_le_sub_right ht.2 _
  have hi := ((hmove t ht s hs' p).1.trans hl)
  have hj := ((hmove t ht s hs' q).2.trans hl)
  apply (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (Y.x s p) _)
    (norm_sub_le_norm_sub_add_norm_sub _ (A Y s q) _)).trans
  change ‖Y.x s p - R.x w.τ p‖ + ‖A Y s q - A R w.τ q‖ ≤ _ at hc
  linarith only [hc,hi,hj]

end ColdSheet.Three.Sheet
