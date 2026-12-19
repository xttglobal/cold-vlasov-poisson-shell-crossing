/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.BootstrapSmooth
import ColdSheet.Three.Sheet.Weights

/-! # A finite starting bound for mixed increments

Spatial and temporal Lipschitz bounds give a geometric mean bound. The
constant may depend on the softened sheet and will disappear on iteration. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Early
open Sheet Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window}
    {u T B b d h a : ℝ}

def Mixed (Y : Sheet) (w : Window) (u B : ℝ) : Prop :=
  ∀ s ∈ w.interval u, ∀ r ∈ w.interval s, ∀ p q,
    ‖(A Y s p - A Y s q) - (A Y r p - A Y r q)‖ ≤ B * gain (w.α s) (s-r) (td p q)

lemma gain_lower (hh : h ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) (ha : a ≤ 1/2) :
    Real.sqrt h * Real.sqrt d ≤ gain a h d := by
  rw [mul_comm,Real.sqrt_eq_rpow d]
  have hle : d^(1/2:ℝ) ≤ d^a := by
    by_cases h0 : d = 0
    · rw [h0, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)]
      exact Real.rpow_nonneg le_rfl _
    exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hd.1 (Ne.symm h0)) hd.2 ha
  exact mul_le_mul hle (cap_ge_sqrt hh.2 hd.1 hd.2) (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hd.1 _)

lemma gain_free (hh : h ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    {α : ℝ} (ha : 0 ≤ a) (ha' : a ≤ α) : h * d^α ≤ gain a h d := by
  have hh' : h ≤ Real.sqrt h := by
    nth_rw 1 [← Real.mul_self_sqrt hh.1]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hh.2)
  rw [mul_comm]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge' hd.1 hd.2 ha ha')
    (hh'.trans (cap_ge_sqrt hh.2 hd.1 hd.2)) hh.1 (Real.rpow_nonneg hd.1 _)

lemma finite_mixed (hT : 0 < T) (hy : SmoothSheet K φ Y (Icc 0 T))
    (hs : 0 ≤ w.start) (hu : u ≤ T) (hm : MapClass X Y w u) (h1 : u-w.start ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ Mixed Y w u M := by
  have hd : ContDiffOn ℝ ∞ (Function.uncurry (A Y)) (Icc 0 T ×ˢ univ) :=
    closed_label hT hy.2.2.1
  obtain ⟨L,hL,hl⟩ := closed_periodic_bound hd (fun s h => lift_deriv (hy.2.1 s h).1)
  refine ⟨2*L,by positivity,fun s hsu r hr p q => ?_⟩
  have hs' : s ∈ Icc 0 T := ⟨hs.trans hsu.1,hsu.2.trans hu⟩
  have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1,hr.2.trans hs'.2⟩
  have ht : s-r ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hr.2,(sub_le_sub hsu.2 hr.1).trans h1⟩
  have hsp (z) (hz : z ∈ Icc 0 T) : ‖A Y z p - A Y z q‖ ≤ L * td p q := by
    simpa only [sub_self,abs_zero,zero_add] using hl z hz z hz p q
  have hti (x) : ‖A Y s x - A Y r x‖ ≤ L * (s-r) := by
    simpa only [td_self,add_zero,abs_of_nonneg ht.1] using hl s hs' r hr' x x
  have ha := ((hm.2.2.2.2.2.2 s hsu).1.2.trans hm.2.2.2.2.1.le)
  have hg := gain_lower ht ⟨td_nonneg p q,td_le_one _ _⟩ ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity))
  rcases le_total (td p q) (s-r) with h | h
  · have he : td p q ≤ Real.sqrt (s-r) * Real.sqrt (td p q) :=
      (Real.mul_self_sqrt (td_nonneg p q)).symm.le.trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _))
    refine (norm_sub_le _ _).trans ((add_le_add (hsp s hs') (hsp r hr')).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  · have he : s-r ≤ Real.sqrt (s-r) * Real.sqrt (td p q) :=
      (Real.mul_self_sqrt ht.1).symm.le.trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _))
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (hti p) (hti q)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)

end ColdSheet.Three.Early
