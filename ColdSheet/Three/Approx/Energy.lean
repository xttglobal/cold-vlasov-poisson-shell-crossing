/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.Collapse
import ColdSheet.Three.Approx.Tidal
import ColdSheet.Three.Density.DirectionLimit

/-! # The integrated inverse frame energy is unbounded at first crossing

A bounded energy would first give a Jacobian floor. The resulting tidal
estimate gives a collapsing vector with exponent 1/16. Applying that same
estimate to this vector improves its exponent to 1/2, forcing divergence. -/
noncomputable section
open Set Real Filter MeasureTheory ColdSheet.Three.BeforeTime
open scoped Topology RealInnerProductSpace
namespace ColdSheet.Three.Approx
open Density
variable {Γ φ : Potential} {K : Field} {X : Sheet} {T C D : ℝ}

lemma second_oscillation (hx : Classical K φ X (Ico 0 T)) (hT : 0 < T)
    (hC : 0 < C) (hD : 0 < D) (q v : E)
    (hb : ∀ s ∈ Ico 0 T, ∀ q v,
      ‖accelDeriv K X s q v‖ ≤ C*(T-s)^(-(25:ℝ)/16)*‖A X s q v‖)
    (hy : ∀ s ∈ Ico 0 T, ‖A X s q v‖ ≤ D*(T-s)^((1:ℝ)/16)) :
    ∃ L : ℝ, 0 < L ∧ ∀ s ∈ Ico 0 T, ‖A X s q v‖^2 ≤ L*(T-s) := by
  have ha : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hb' (u) (hu : u ∈ Ioo 0 T) :
      ‖accelDeriv K X u q v‖ ≤ C*D*(T-u)^((1:ℝ)/2-2) := by
    have ht := Ioo_subset_Ico_self hu
    have hτ := sub_pos.mpr hu.2
    refine (hb u ht q v).trans ((mul_le_mul_of_nonneg_left (hy u ht) (by positivity)).trans_eq ?_)
    rw [mul_mul_mul_comm,← rpow_add hτ]
    norm_num
  let B := ‖DV X 0 q v‖
  let R := travelCost T B (C*D) (1/2)
  have hR : 0 < R := travelCost_pos hT (norm_nonneg _) (mul_pos hC hD) ha
  refine ⟨(R+1)^2,by positivity,fun s hs => ?_⟩
  have hτ := sub_pos.mpr hs.2
  have hc : Continuous (fun u : ℝ => D*(T-u)^((1:ℝ)/16)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by norm_num)))
  have he : ∀ᶠ u in 𝓝[<] T, D*(T-u)^((1:ℝ)/16) < √(T-s) :=
    ((hc.tendsto T).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rw [sub_self,zero_rpow (by norm_num),mul_zero]; exact sqrt_pos.mpr hτ))
  have hl : ∀ᶠ u in 𝓝[<] T, u ∈ Ico s T := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2),self_mem_nhdsWithin]
      with u h₁ h₂ using ⟨le_of_lt h₁,h₂⟩
  obtain ⟨u,hu,hu'⟩ := (hl.and he).exists
  have ho := vector_oscillation hx q v ha (mul_pos hC hD) (le_refl B) hb' hs hu
  rw [norm_sub_rev,← sqrt_eq_rpow] at ho
  have h : ‖A X s q v‖ ≤ (R+1)*√(T-s) := by
    rw [add_mul,one_mul]
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add ho ((hy u ⟨hs.1.trans hu.1,hu.2⟩).trans hu'.le))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [mul_pow,sq_sqrt hτ.le])

theorem energy_unbounded (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 T))
    (hT : 0 < T) (hn : Tendsto (fun s => ⨅ q, J X s q) (𝓝[<] T) (𝓝 0)) (M : ℝ) :
    ∃ q, ∃ t ∈ Ico (0:ℝ) T, M < ∫ s in Ico 0 t, energy X q s := by
  by_contra! hb
  obtain ⟨c,hc,hfloor⟩ := jacobian_floor hg hφ hx (show 0 < |M|+1 by positivity)
    (fun q u hu => (hb q u hu).trans ((le_abs_self M).trans (le_add_of_nonneg_right one_pos.le)))
  obtain ⟨C,hC,htidal⟩ := tidal_bound hg hφ hx hT hc hfloor
  obtain ⟨D,hD,hosc⟩ := first_oscillation hg hφ hx hT hC htidal
  obtain ⟨q,v,hv,hy⟩ := collapsing_vector hx hT hn (by norm_num : (0:ℝ) < 1/16) hosc
  obtain ⟨L,hL,hl⟩ := second_oscillation hx hT hC (add_pos one_pos hD) q v htidal hy
  have he : ContinuousOn (energy X q) (Ico 0 T) :=
    continuousOn_finsetSum _ fun i _ => (cont_time (normal_smooth hx i).continuousOn q).norm.pow 2
  have hi (s) (hs : s ∈ Ico 0 T) : 1/L ≤ energy X q s * (T-s) := by
    have hinv : 1 ≤ ‖A X s q v‖^2 * energy X q s :=
      inverse_stretch_lower v _ (fun i => waveNormal X i s q) hv fun i =>
        (real_inner_comm _ _).trans (normal_pair hx hs i q v)
    have hp : 0 ≤ energy X q s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (div_le_iff₀ hL).mpr (hinv.trans
      ((mul_le_mul_of_nonneg_right (hl s hs) hp).trans_eq (by ring)))
  obtain ⟨t,ht,hbig⟩ := inverse_stretch_diverges hT (one_div_pos.mpr hL) he hi M
  exact hbig.not_ge (hb q t ht)

end ColdSheet.Three.Approx
