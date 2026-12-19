/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Term

/-! # A periodic cutoff with a relative Lipschitz bound -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry
variable {d r ε R L : ℝ} {p u v : E}

def contactRadius (d ε L : ℝ) := max (L*(d+ε)) ((4*ε)^3/d^2)
def contactCut (p : E) (R : ℝ) : Potential :=
  fun u => min 1 (max 0 (td u p/R - 1))

lemma contactCut_periodic (p : E) (R : ℝ) : Periodic3 (contactCut p R) := by
  intro u v he
  simp only [contactCut,td,he]

lemma contactCut_cont (p : E) (R : ℝ) : Continuous (contactCut p R) := by
  have ht : Continuous (fun u => td u p) :=
    continuous_td.comp (f := fun u : E => (u,p)) (continuous_id.prodMk continuous_const)
  exact continuous_const.min (continuous_const.max ((ht.div_const R).sub continuous_const))

lemma contactCut_range (p : E) (R : ℝ) (u : E) : contactCut p R u ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma contactCut_zero (hR : 0 < R) (hr : td u p ≤ R) : contactCut p R u = 0 := by
  rw [contactCut,max_eq_left (sub_nonpos.mpr ((div_le_one hR).mpr hr)),min_eq_right zero_le_one]

lemma contactCut_one (hR : 0 < R) (hr : 2*R ≤ td u p) : contactCut p R u = 1 := by
  have h := (le_div_iff₀ hR).mpr hr
  exact min_eq_left (le_max_of_le_right (by linarith only [h]))

lemma contactCut_lip (p : E) (hR : 0 < R) (u v : E) (hu : 0 < td u p) :
    |contactCut p R u-contactCut p R v| ≤ 4*td u v/td u p := by
  have hn := td_nonneg u v
  have ht := td_triangle u v p
  rcases le_or_gt (td u p) (4*R) with hb|hb
  · have hj : |td u p - td v p| ≤ td u v := by
      have hv := td_triangle v u p
      rw [td_comm v u] at hv
      exact abs_le.mpr ⟨by linarith only [hv],by linarith only [ht]⟩
    apply le_trans (abs_min_sub_min_le_max _ _ _ _)
    refine max_le ?_ ((abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_))
    · rw [sub_self,abs_zero]; positivity
    · rw [sub_self,abs_zero]; positivity
    rw [sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hR]
    refine (div_le_div_of_nonneg_right hj hR.le).trans ?_
    rw [div_le_div_iff₀ hR hu,mul_assoc,mul_comm (4:ℝ)]
    simpa only [mul_assoc, mul_comm (4:ℝ)] using mul_le_mul_of_nonneg_left hb hn
  rw [contactCut_one hR (by linarith only [hb,hR] : 2*R ≤ td u p)]
  by_cases hv : 2*R ≤ td v p
  · rw [contactCut_one hR hv,sub_self,abs_zero]; positivity
  have hv' := contactCut_range p R v
  rw [abs_of_nonneg (sub_nonneg.mpr hv'.2)]
  exact (sub_le_self _ hv'.1).trans ((one_le_div hu).mpr (by linarith only [ht,hv,hb,hu]))

lemma contactRadius_pos (hd : 0 < d) (he : 0 < ε) (hL : 0 < L) :
    0 < contactRadius d ε L :=
  lt_max_of_lt_left (mul_pos hL (add_pos hd he))

lemma contactCut_active (hd : 0 < d) (he : 0 < ε) (hL : 0 < L)
    (hne : contactCut p (contactRadius d ε L) u ≠ 0) :
    L*d ≤ td u p ∧ L*ε ≤ td u p ∧ 4*ε ≤ d^(2/3:ℝ) * td u p^(1/3:ℝ) := by
  have hr := contactRadius_pos hd he hL
  have hs : contactRadius d ε L ≤ td u p :=
    le_of_not_gt fun h => hne (contactCut_zero hr h.le)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hs
  refine ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) hL.le).trans h₁,
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd.le) hL.le).trans h₁,?_⟩
  have ht := hr.trans_le hs
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3:ℕ) ≠ 0)).mp
  rw [mul_pow (d^(2/3:ℝ)) (td u p^(1/3:ℝ)),← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast ht.le]
  norm_num
  simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < d^2)).mp h₂

end ColdSheet.Three.Geometry
