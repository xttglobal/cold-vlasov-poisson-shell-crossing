/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Range
import ColdSheet.Three.Edge.Term

/-! # Match by a nearest point of the other chart image -/
noncomputable section
open Set Filter Metric
namespace ColdSheet.Three.Geometry.Paired

variable {i : Fin 3} {o p q : E} {X Y : Sheet} {w : Window}
    {R δ c D T H M t d ε : ℝ} {z y : Z}

lemma radius_transfer {u v : E} (hd : td p q ≤ d) (h : ‖u-v‖ ≤ M*d)
    (hs : M*d+d ≤ td u p/2) : td u p/2 ≤ td v q := by
  have hh := td_triangle u v p
  have h₁ := td_triangle v q p
  rw [td_comm q p] at h₁
  linarith only [hh,h₁,hs,hd,(td_le_norm_sub u v).trans h]

lemma bounds_parts (h : ‖z.2-y.2‖ + |z.1-y.1| * td z.2 p ≤ M*d) :
    ‖z.2-y.2‖ ≤ M*d ∧ |z.1-y.1| * td z.2 p ≤ M*d :=
  ⟨(le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (td_nonneg _ _))).trans h,
   (le_add_of_nonneg_left (norm_nonneg _)).trans h⟩

lemma keep_time (hy : y.1 ∈ w.interval t)
    (he : z ∉ edgeRegion w t p d M) (h : |z.1-y.1| * td z.2 p ≤ M*d) :
    y.1 ∈ Ioo w.start t := by
  have ht : M*d < min (z.1-w.start) (t-z.1)*td z.2 p := not_le.mp he
  have hh := lt_of_mul_lt_mul_right (h.trans_lt ht) (td_nonneg _ _)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  rw [abs_lt] at h₁ h₂
  exact ⟨by linarith only [h₁.2],by linarith only [h₂.1]⟩

lemma in_other (hR : 0 < R) (hδ : 0 < δ) (hM : 0 < M) (hH : 0 < H)
    (h₁ : 4*(M+1) ≤ T) (h₂ : 4*M ≤ R*T) (h₃ : 4*(1+H) ≤ δ*T)
    (hd : 0 < d) (hε : 0 < ε) (hobs : td p q ≤ d)
    (ht : T*d ≤ td z.2 p) (ht' : T*ε ≤ td z.2 p)
    (hu : ‖z.2-o‖ < R/2) (hz : td (Y.x z.1 z.2) (Y.x z.1 p) ≤ ε)
    (he : z ∉ edgeRegion w t p d M) (hy : y ∈ box w t o R)
    (hh : ‖z.2-y.2‖ + |z.1-y.1| * td z.2 p ≤ M*d)
    (hnear : ‖chart i Y p z-chart i Y q y‖ ≤ H*d) :
    y ∈ domain Y w t o R δ q := by
  obtain ⟨hs,hu',hg⟩ := size_bounds hR hδ hM hH h₁ h₂ h₃ hd hε (td_le_one _ _) ht ht'
  obtain ⟨hspace,htime⟩ := bounds_parts hh
  refine ⟨keep_time hy.1 he htime,?_,?_⟩
  · have h := norm_sub_le_norm_sub_add_norm_sub y.2 z.2 o
    rw [norm_sub_rev y.2 z.2] at h
    linarith only [h,hu,hu',hspace]
  · exact (close_gap hnear hz).trans_lt
      (hg.trans_le (mul_le_mul_of_nonneg_left (radius_transfer hobs hspace hs) hδ.le))

lemma matched (hR : 0 < R) (hδ : 0 < δ) (hM : 0 < M) (hH : 0 < H)
    (hc : 0 < c) (hD : 0 < D) (hh : 2*D*H ≤ M)
    (h₁ : 4*(M+1) ≤ T) (h₂ : 4*M ≤ R*T) (h₃ : 4*(1+H) ≤ δ*T)
    (hy : MapClass X Y w t) (hb : Bounds i Y w t o R δ c D)
    (hl : ∀ s ∈ w.interval t, ∀ u v, ‖Y.x s u-Y.x s v‖ ≤ H*‖u-v‖)
    (hd : 0 < d) (hε : 0 < ε) (hobs : ‖p-q‖ = d)
    (ht : T*d ≤ td z.2 p) (ht' : T*ε ≤ td z.2 p)
    (hu : ‖z.2-o‖ < R/2) (hz : td (Y.x z.1 z.2) (Y.x z.1 p) ≤ ε)
    (hmem : z ∈ domain Y w t o R δ p) (he : z ∉ edgeRegion w t p d M) :
    chart i Y p z ∈ chart i Y q '' domain Y w t o R δ q := by
  have hs := domain_sub _ _ _ _ _ _ _ hmem
  have hf : ContinuousOn (chart i Y q) (box w t o R) :=
    (chart_cont hy i q).mono (prod_mono_right (subset_univ _))
  refine interior_min (domain_sub _ _ _ _ _ _ _) (isCompact_Icc.prod (isCompact_closedBall o R))
    hf (hb.open_at hδ hc hy q) hs ?_
  intro y hy' h
  have hnear := h.trans (observer_change (hl _ hs.1) hobs z.2 i)
  exact in_other hR hδ hM hH h₁ h₂ h₃ hd hε ((td_le_norm_sub _ _).trans hobs.le)
    ht ht' hu hz he hy' (close_charts hb hD hh hl hobs hmem hy' hnear) hnear

end ColdSheet.Three.Geometry.Paired
