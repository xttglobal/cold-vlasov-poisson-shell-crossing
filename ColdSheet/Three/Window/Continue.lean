/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Window.Advance

/-! # Persistence of the class by a finite sequence of overlapping time intervals -/
noncomputable section
open Set Filter MeasureTheory
namespace ColdSheet.Three.Bootstrap
variable {w : Window} {R Y : Sheet} {K : Field} {φ : Potential} {T t u : ℝ}

lemma of_slices (hT : 0 < T) (hy : SmoothSheet K φ Y (Icc 0 T))
    (h0 : 0 ≤ w.start) (ht : t ∈ w.interval T) (hw : T ≤ w.τ+w.h/2)
    (ha : AntitoneOn w.α (w.interval T))
    (hi : ∀ s ∈ w.interval T, w.α s ∈ Icc w.aMin w.aMax)
    (hb : MapClass R Y w w.start)
    (hs : ∀ s ∈ w.interval t, Slice K R Y w s 1) : MapClass R Y w t := by
  have hsub : w.interval t ⊆ Icc 0 T := Icc_subset_Icc h0 ht.2
  have hvel (q : E) (s) (hs' : s ∈ w.interval t) (u) (hu : u ∈ w.interval t) :
      ‖Y.v s q - Y.v u q‖ ≤ w.BF * |s-u| := by
    have hd (z) (hz : z ∈ w.interval t) :=
      (hy.2.2.2.2 z (hsub hz) q).2.mono hsub
    have hF (z) (hz : z ∈ w.interval t) : ‖F K (Y.x z) q‖ ≤ w.BF := by
      simpa only [one_mul] using (hs z hz).2.2.2.1 q
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hF hu hs'
  have hsub' : w.interval t ⊆ w.interval T := Icc_subset_Icc_right ht.2
  refine ⟨⟨ht.1,ht.2.trans hw⟩,Sheet.regularity_mono (regular hT hy) hsub,
    ha.mono hsub',hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2.1,?_⟩
  intro s hs'
  obtain ⟨hx,hA,hv,_,hh⟩ := hs s hs'
  rw [one_mul] at hh
  refine ⟨hi s (hsub' hs'),?_,Eventually.of_forall (fun q => ?_),hh,fun u hu q =>
    hvel q s hs' u hu⟩
  · exact (add_le_add (ciSup_le hx) (ciSup_le hA)).trans (le_of_eq (by ring))
  · simpa only [one_mul] using hv q

theorem persist (hT : 0 < T) (hy : SmoothSheet K φ Y (Icc 0 T))
    (h0 : 0 ≤ w.start) (ht : w.start ≤ T) (hw : T ≤ w.τ+w.h/2)
    (ha : AntitoneOn w.α (w.interval T))
    (hi : ∀ s ∈ w.interval T, w.α s ∈ Icc w.aMin w.aMax)
    (hp : 0 < w.C₀*w.h) (hη : 0 < w.η) (hF : 0 < w.BF) (hB : 0 < w.BStar)
    (hb : MapClass R Y w w.start)
    (himprove : ∀ u ∈ w.interval T, MapClass R Y w u → Slice K R Y w u (3/4)) :
    MapClass R Y w T := by
  obtain ⟨d,hd,hstep⟩ := advance (R := R) hT hy hp hη hF hB
  refine finite_steps (P := MapClass R Y w) ht hd hb ?_
  intro u hu hm t ht htu
  have ht' : t ∈ w.interval T := ⟨hu.1.trans ht.1,ht.2⟩
  refine of_slices hT hy h0 ht' hw ha hi hb ?_
  intro s hs
  have hs' : s ∈ w.interval T := ⟨hs.1,hs.2.trans ht.2⟩
  let r := min s u
  have hr : r ∈ w.interval u := ⟨le_min hs.1 hu.1,min_le_right _ _⟩
  have hr' : r ∈ w.interval T := ⟨hr.1,hr.2.trans hu.2⟩
  have hrs : r ≤ s := min_le_left _ _
  have hsr : |s-r| ≤ d := by
    rw [abs_of_nonneg (sub_nonneg.mpr hrs),sub_le_iff_le_add,add_min]
    exact le_min (le_add_of_nonneg_left hd.le) (hs.2.trans (sub_le_iff_le_add.mp htu))
  exact hstep r ⟨h0.trans hr'.1,hr'.2⟩ s ⟨h0.trans hs'.1,hs'.2⟩ hsr
    (hb.2.2.2.1.le.trans (hi s hs').1) ((hi s hs').2.trans hb.2.2.2.2.1.le) (ha hr' hs' hrs)
    (himprove r hr' (Sheet.mapClass_mono hm hr))

end ColdSheet.Three.Bootstrap
