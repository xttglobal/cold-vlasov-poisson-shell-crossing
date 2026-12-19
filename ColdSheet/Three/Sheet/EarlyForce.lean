/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Dyadic
import ColdSheet.Three.Geometry.Velocity
import ColdSheet.Three.Kernel.Basic

/-! # The force near a single nonsingular configuration
Both moving pair separations are controlled in a ball centred at the
common map. No inverse or smooth density for the competitor is required. -/
noncomputable section
open Set MeasureTheory Filter
open ColdSheet.Three.Geometry
namespace ColdSheet.Three.Sheet

variable {K Z X Y : Field} {Γ : Potential} {k d D M : ℝ}

theorem positive_lower (hZ : Lift Z) (hreg : ContDiff ℝ 1 Z)
    (hdet : ∀ q, 0 < (fderiv ℝ Z q).toLinearMap.det) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ ∀ q p, 2*k*td q p ≤ td (Z q) (Z p) := by
  have hc := hreg.continuous_fderiv one_ne_zero
  obtain ⟨B,hB⟩ := periodic_bounded (lift_deriv hZ) hc
  obtain ⟨C,hC,hd⟩ := det_lower_uniform B ((norm_nonneg _).trans (hB 0))
  obtain ⟨z,hz,hm⟩ := isCompact_cube.exists_isMinOn ⟨_,rep_mem 0⟩
    (jac_smooth.continuous.comp hc).continuousOn
  let a := jac (fderiv ℝ Z z)
  have ha : 0 < a := hdet _
  have hmin (p : E) : a ≤ jac (fderiv ℝ Z p) := by
    have hh : a ≤ jac (fderiv ℝ Z (rep (proj p))) := hm (rep_mem _)
    rwa [lift_deriv hZ _ _ (proj_rep _)] at hh
  have hlow : ∀ p q, a/C * ‖p-q‖ ≤ ‖Z p - Z q‖ := by
    apply lift_lower hZ hreg (fun p => (hdet p).ne') (div_pos ha hC)
    intro p v
    rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm _ C]
    exact (mul_le_mul_of_nonneg_right (hmin p) (norm_nonneg _)).trans (hd _ (hB p) v)
  refine ⟨min 1 (a/C/2), by positivity,min_le_left _ _,fun q p => ?_⟩
  obtain ⟨y,hy,hdist⟩ := nearest (Z q) (Z p)
  let b := y-Z q
  have hb : proj b = 0 := by unfold b; rw [proj_sub,hy,sub_self]
  have hq : td q p ≤ ‖q+b-p‖ := by
    have hh := td_le_norm_sub (q+b) p
    unfold td at hh
    rwa [proj_add,hb,add_zero] at hh
  have h := hlow (q+b) p
  rw [translate hZ hb,show Z q + b = y by unfold b; abel,hdist] at h
  refine (mul_le_mul ?_ hq (td_nonneg _ _) (div_pos ha hC).le).trans h
  linarith only [min_le_right (1:ℝ) (a/C/2)]

private lemma kernel_local (hg : IsGreen Γ K) (hk : 0 < k) (hd : 0 < d)
    (hM : 0 < M) (hb : ∀ v, proj v ≠ 0 → ‖fderiv ℝ K v‖ ≤ M / td v 0^3)
    {x y z : E} (hz : 2*k*d ≤ td z 0) (hx : ‖x-z‖ ≤ k*d) (hy : ‖y-z‖ ≤ k*d)
    (hxy : ‖y-x‖ ≤ 2 * min D d) :
    ‖K y - K x‖ ≤ (2*M/k^3) * min D d / d^3 := by
  have hsep (v : E) (hv : v ∈ Metric.closedBall z (k*d)) : k*d ≤ td v 0 := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hv
    linarith only [td_triangle z v 0,td_le_norm_sub z v,hz,hv]
  have hs (v : E) (hv : v ∈ Metric.closedBall z (k*d)) : proj v ≠ 0 := by
    intro he
    have h0 := (td_zero_iff v 0).mpr (he.trans proj_zero.symm)
    exact (mul_pos hk hd).not_ge ((hsep _ hv).trans h0.le)
  have h := (convex_closedBall z (k*d)).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (Kernel.smooth_off hg (hs v hv)).differentiableAt (by simp))
    (fun v hv => (hb v (hs _ hv)).trans
      (div_le_div_of_nonneg_left hM.le (pow_pos (mul_pos hk hd) _)
        (pow_le_pow_left₀ (mul_pos hk hd).le (hsep v hv) 3)))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy))
  exact h.trans ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq (by
    field_simp))

def nearMap (Z X : Field) (k : ℝ) : Prop :=
  ∀ q p, ‖(X q - X p) - (Z q - Z p)‖ ≤ k * td q p

theorem early_force (hg : IsGreen Γ K) (hk : 0 < k) (hk' : k ≤ 1)
    (hz : ∀ q p, 2*k * td q p ≤ td (Z q) (Z p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y, nearMap Z X k → nearMap Z Y k →
      ∀ D : ℝ, 0 ≤ D → (∀ p, ‖Y p - X p‖ ≤ D) →
      ∀ q, Absolute K X q → Absolute K Y q →
      ∀ n : ℕ, ‖F K Y q - F K X q‖ ≤ C * (scale n + n*D) := by
  obtain ⟨M,hM,hb⟩ := hg.2.2.2.2.2.2.2.2.2.2 1
  have hb' (v : E) (hv : proj v ≠ 0) :
      ‖fderiv ℝ K v‖ ≤ M / td v 0^3 := by
    simpa only [norm_iteratedFDeriv_one] using hb v hv
  refine ⟨128*(2*M/k^3),by positivity,?_⟩
  intro X Y hx hy D hD hsup q hix hiy n
  rw [F,F,← integral_sub hiy hix]
  apply (norm_integral_le_integral_norm _).trans
  have hxy (p : E) : ‖(Y q-Y p) - (X q-X p)‖ ≤ 2 * min D (td q p) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (2:ℝ))]
    refine le_min ?_ ?_
    · rw [sub_sub_sub_comm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hsup _) (hsup _))
    · have h := (norm_sub_le_norm_sub_add_norm_sub (Y q-Y p) (Z q-Z p) (X q-X p))
      rw [norm_sub_rev (Z q-Z p) (X q-X p)] at h
      have hkq := mul_le_of_le_one_left (td_nonneg q p) hk'
      rw [two_mul]
      exact h.trans (add_le_add ((hy q p).trans hkq) ((hx q p).trans hkq))
  refine dyadic_force (q := q) (by positivity) hD (hiy.sub hix).norm ?_ ?_ n
  · intro p hp
    have hh := hxy p
    rw [hp,min_eq_right hD,mul_zero] at hh
    rw [Pi.sub_apply,sub_eq_zero.mp (norm_le_zero_iff.mp hh),sub_self,norm_zero]
  · intro p hp
    have hq : 2*k*td q p ≤ td (Z q - Z p) 0 := by
      rw [← norm_wrap (Z q - Z p) 0,sub_zero,norm_wrap]
      exact hz _ _
    exact kernel_local hg hk hp hM hb' hq (hx q p) (hy q p) (hxy p)

end ColdSheet.Three.Sheet
