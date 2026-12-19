/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Bounds
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # An unmatched contact must be next to the time boundary -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ColdSheet.Three.Geometry.Paired

lemma interior_min {f : Z → Z} {S T : Set Z} (hTS : T ⊆ S) (hc : IsCompact S)
    (hf : ContinuousOn f S) (hop : ∀ y ∈ T, f '' T ∈ 𝓝 (f y))
    {x z : Z} (hz : z ∈ S) (hin : ∀ y ∈ S, ‖x-f y‖ ≤ ‖x-f z‖ → y ∈ T) : x ∈ f '' T := by
  have hd : ContinuousOn (fun y => dist (f y) x) S :=
    continuous_dist.comp_continuousOn (hf.prodMk continuousOn_const)
  obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn ⟨_,hz⟩ hd
  have hty : y ∈ T := hin y hy (by rw [← dist_eq_norm,← dist_eq_norm,dist_comm x,dist_comm x]; exact hm hz)
  by_cases he : f y = x
  · exact ⟨y,hty,he⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hop y hty)
  obtain ⟨u,hu,hlt⟩ := exists_dist_lt_lt hr (dist_pos.mpr he) (lt_add_of_pos_right _ hr)
  obtain ⟨v,hv,hvu⟩ := hball (mem_ball.mpr (by rw [dist_comm]; exact hu))
  exact False.elim ((hm (hTS hv)).not_gt (hvu.symm ▸ hlt))

variable {i : Fin 3} {o p q : E} {X Y : Sheet} {w : Window}
    {R δ c D T H M t d ε : ℝ} {z y : Z}

lemma observer_change {s : ℝ} (hl : ∀ u v, ‖Y.x s u-Y.x s v‖ ≤ H*‖u-v‖)
    (hd : ‖p-q‖ = d) (u : E) (i : Fin 3) :
    ‖chart i Y p (s,u)-chart i Y q (s,u)‖ ≤ H*d := by
  rw [← hd,Prod.norm_def]
  change max ‖u i - u i‖ ‖Y.x s u-Y.x s p-(Y.x s u-Y.x s q)‖ ≤ _
  rw [sub_self,norm_zero,sub_sub_sub_cancel_left,norm_sub_rev, max_eq_right (norm_nonneg _)]
  exact hl p q

lemma close_charts (hb : Bounds i Y w t o R δ c D) (hD : 0 < D) (hh : 2*D*H ≤ M)
    (hl : ∀ s ∈ w.interval t, ∀ u v, ‖Y.x s u-Y.x s v‖ ≤ H*‖u-v‖)
    (hd : ‖p-q‖ = d) (hz : z ∈ domain Y w t o R δ p) (hy : y ∈ box w t o R)
    (he : ‖chart i Y p z-chart i Y q y‖ ≤ H*d) :
    ‖z.2-y.2‖ + |z.1-y.1| * td z.2 p ≤ M*d := by
  refine ((hb p z hz).2 y hy).trans ?_
  have ht := norm_sub_le_norm_sub_add_norm_sub (chart i Y p z) (chart i Y q y) (chart i Y p y)
  rw [norm_sub_rev (chart i Y q y)] at ht
  have h₁ := observer_change (hl _ hy.1) hd y.2 i
  refine (mul_le_mul_of_nonneg_left (ht.trans (add_le_add he h₁)) hD.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh ((norm_nonneg _).trans_eq hd))
  exact le_of_eq (by ring)

lemma close_gap (he : ‖chart i Y p z-chart i Y q y‖ ≤ H*d)
    (hz : td (Y.x z.1 z.2) (Y.x z.1 p) ≤ ε) :
    td (Y.x y.1 y.2) (Y.x y.1 q) ≤ ε + H*d := by
  rw [← td_gap,add_comm]
  refine (td_triangle _ (gap Y z.1 z.2 p) _).trans (add_le_add ?_ ?_)
  · rw [td_comm]
    exact (td_le_norm_sub _ _).trans ((le_max_right _ _).trans (by rw [Prod.norm_def] at he; exact he))
  · rwa [td_gap]

lemma size_choice (hR : 0 < R) (hδ : 0 < δ) (hM : 0 < M) (hH : 0 < H) :
    ∃ T : ℝ, 2 ≤ T ∧ 4*(M+1) ≤ T ∧ 4*M ≤ R*T ∧ 4*(1+H) ≤ δ*T := by
  let T := max (4*(M+1)) (max (4*M/R) (4*(1+H)/δ))
  have h₁ : 4*(M+1) ≤ T := le_max_left _ _
  exact ⟨T,by linarith only [h₁,hM],h₁,
    by rw [mul_comm R]; exact (div_le_iff₀ hR).mp ((le_max_left _ _).trans (le_max_right _ _)),
    by rw [mul_comm δ]; exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans (le_max_right _ _))⟩

lemma size_bounds {r : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hM : 0 < M) (hH : 0 < H)
    (h₁ : 4*(M+1) ≤ T) (h₂ : 4*M ≤ R*T) (h₃ : 4*(1+H) ≤ δ*T)
    (hd : 0 < d) (he : 0 < ε) (hr : r ≤ 1) (ht : T*d ≤ r) (ht' : T*ε ≤ r) :
    M*d + d ≤ r/2 ∧ M*d < R/2 ∧ ε + H*d < δ * (r/2) := by
  have hpos : 0 < T := lt_of_lt_of_le (by positivity) h₁
  have hr' : 0 < r := (mul_pos hpos hd).trans_le ht
  have hmax : T * max ε d ≤ r := by rw [mul_max_of_nonneg _ _ hpos.le]; exact max_le ht' ht
  have hgap : 4*(1+H)*max ε d ≤ δ*r := by
    refine (mul_le_mul_of_nonneg_right h₃ (le_max_of_le_left he.le)).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmax hδ.le
  refine ⟨by linarith only [ht,mul_le_mul_of_nonneg_right h₁ hd.le,hr'],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h₂ hd.le,mul_le_mul_of_nonneg_left (ht.trans hr) hR.le,hR]
  · have hga := mul_le_mul_of_nonneg_left (le_max_right ε d) hH.le
    linarith only [hgap,hga,le_max_left ε d,mul_pos hδ hr']

end ColdSheet.Three.Geometry.Paired
