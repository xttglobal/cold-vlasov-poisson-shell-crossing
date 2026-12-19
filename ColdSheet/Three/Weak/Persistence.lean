/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Annuli
import ColdSheet.Three.Geometry.Distance

/-! # A fixed-time ball bound from the space-time count

Pairs closer than b/2 remain within b on an interval of length c b.
The single extra logarithm in this argument is summable in the square
integral, so no new slice estimate is needed there. -/
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace ColdSheet.Three.Weak
open Limit Geometry

variable {T t r : ℝ} {X : Sheet} {D : ℝ}

/-- A one-sided or two-sided observation window of prescribed length. -/
theorem time_window (ht : t ∈ Icc 0 T) (hr : 0 ≤ r) (hT : r ≤ T) :
    ∃ a : ℝ, Icc a (a+r) ⊆ Icc 0 T ∧ ∀ s ∈ Icc a (a+r), dist s t ≤ r := by
  let a := min t (T-r)
  have h₁ : 0 ≤ a := le_min ht.1 (sub_nonneg.mpr hT)
  have h₂ : a+r ≤ T := le_sub_iff_add_le.mp (min_le_right _ _)
  have h₃ : a ≤ t := min_le_left _ _
  have h₄ : t ≤ a+r := sub_le_iff_le_add.mp (le_min (sub_le_self _ hr)
    (sub_le_sub_right ht.2 r))
  refine ⟨a,Icc_subset_Icc h₁ h₂,fun s hs => ?_⟩
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [hs.1,h₄], by linarith only [hs.2,h₃]⟩

def ballLabels (X : Sheet) (t : ℝ) (q : E) (n : ℕ) : Set E :=
  {p | td (X.x t q) (X.x t p) ≤ scale n}

private theorem pair_persists {s : ℝ} {q p : E} {V : ℝ≥0} {n : ℕ}
    (hv : ∀ x, LipschitzOnWith V (fun u => X.x u x) (Icc 0 T))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hdt : V * dist s t ≤ scale n / 4)
    (hp : p ∈ ballLabels X t q (n+1)) : p ∈ ballLabels X s q n := by
  have hx (x : E) : td (X.x s x) (X.x t x) ≤ scale n / 4 :=
    (td_le_norm_sub _ _).trans (by
      rw [← dist_eq_norm]
      exact ((hv x).dist_le_mul s hs t ht).trans hdt)
  change td (X.x t q) (X.x t p) ≤ scale (n+1) at hp
  rw [scale_succ] at hp
  refine (td_triangle _ (X.x t q) _).trans ?_
  refine (add_le_add (hx q) ((td_triangle _ (X.x t p) _).trans
    (add_le_add hp ((td_comm _ _).le.trans (hx p))))).trans ?_
  exact le_of_eq (by ring)

theorem ball_persistence (hT : 0 < T) (hr : Regularity X (Icc 0 T))
    (hc : BallCount X (Icc 0 T) D) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 T, ∀ q n,
      dq.real (ballLabels X t q (n+1)) ≤ D/c * ((n:ℝ)+1) * scale n ^ 2 := by
  obtain ⟨V,hv⟩ := position_lip_time hr
  let c := min T ((1/4:ℝ) / (V+1))
  have hv₀ : 0 ≤ (V:ℝ) := V.coe_nonneg
  have hc₀ : 0 < c := lt_min hT (div_pos (by norm_num) (by positivity))
  have hc₁ : V * c ≤ 1/4 := by
    have h := (le_div_iff₀ (show 0 < (V:ℝ) + 1 by positivity)).mp
      (show c ≤ 1 / 4 / ((V:ℝ)+1) from min_le_right _ _)
    linarith only [h,hc₀]
  refine ⟨c,hc₀,?_⟩
  intro t ht q n
  have hb := scale_pos n
  have hb₁ : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlen : c * scale n ≤ T :=
    (mul_le_of_le_one_right hc₀.le hb₁).trans (min_le_left _ _)
  obtain ⟨a,ha,hwin⟩ := time_window ht (mul_pos hc₀ hb).le hlen
  let J := Icc a (a+c*scale n)
  have hs : J ×ˢ ballLabels X t q (n+1) ⊆
      {z : ℝ × E | td (X.x z.1 q) (X.x z.1 z.2) ≤ scale n} := by
    rintro ⟨s,p⟩ ⟨hs,hp⟩
    refine pair_persists hv (ha hs) ht ?_ hp
    calc
      _ ≤ V * (c * scale n) := mul_le_mul_of_nonneg_left (hwin s hs) hv₀
      _ = (V * c) * scale n := (mul_assoc _ _ _).symm
      _ ≤ (1/4:ℝ) * scale n := mul_le_mul_of_nonneg_right hc₁ hb.le
      _ = _ := by ring
  have hm := (measureReal_mono (μ := labelsTime T) hs).trans (hc q n)
  have hJ : (volume.restrict (Icc (0:ℝ) T)).real J = c * scale n := by
    rw [measureReal_restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left ha,
      Real.volume_real_Icc_of_le (le_add_of_nonneg_right (mul_pos hc₀ hb).le), add_sub_cancel_left]
  rw [measureReal_prod_prod,hJ] at hm
  apply le_of_mul_le_mul_left _ (mul_pos hc₀ hb)
  exact hm.trans_eq (by field_simp)

end ColdSheet.Three.Weak
