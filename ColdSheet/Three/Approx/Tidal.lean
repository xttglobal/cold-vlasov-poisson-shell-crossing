/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.PowerWeight
import ColdSheet.Three.Approx.Oscillation

/-! # Two integrations of a material vector at a collapsing label -/
noncomputable section
open Set Real ColdSheet.Three.BeforeTime
open scoped ContDiff
namespace ColdSheet.Three.Approx
open Density
variable {Γ φ : Potential} {K : Field} {X : Sheet} {s t T c B C H τ : ℝ}

lemma floor_log_bound (hB : 0 < B) (hc : 0 < c) (hτ : 0 < τ) (hT : τ ≤ T)
    (hH : 0 < log H) :
    B * (c*τ^((3:ℝ)/2))⁻¹ * log H * (1+|log (c*τ^((3:ℝ)/2))|) ≤
      (B*c⁻¹*log H*(2+|log c|)*clockCost T (1/16))*τ^(-(25:ℝ)/16) := by
  have hh := log_clock hτ hT (by norm_num : (0:ℝ) < 1/16)
  have h' : 1+|log τ| ≤ clockCost T (1/16)*τ^(-(1:ℝ)/16) := by
    rw [neg_div,rpow_neg hτ.le,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr hh
  have h := (log_floor hc hτ).trans (mul_le_mul_of_nonneg_left h' (by positivity))
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ B * (c*τ^((3:ℝ)/2))⁻¹ * log H)).trans_eq ?_
  rw [mul_inv, ← rpow_neg hτ.le,show -(25:ℝ)/16 = -(3/2) + -1/16 by norm_num,
    rpow_add hτ]
  ring

theorem tidal_bound (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 T))
    (hT : 0 < T) (hc : 0 < c)
    (hb : ∀ s ∈ Ico 0 T, ∀ q, c*(T-s)^((3:ℝ)/2) ≤ J X s q) :
    ∃ D : ℝ, 0 < D ∧ ∀ s ∈ Ico 0 T, ∀ q v,
      ‖accelDeriv K X s q v‖ ≤ D*(T-s)^(-(25:ℝ)/16)*‖A X s q v‖ := by
  obtain ⟨M,hM,hm⟩ := stretch_floor hg hφ hx hT hc
  obtain ⟨H,hH,hh⟩ := floor_holder hg hx hT hM hc
    (fun s hs q => ⟨hm s hs q,hb s hs q⟩)
  have hα : (1/24:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨B,hB,hb'⟩ := tidal_cost hg hM hα
  have hl : 0 < log H := zero_lt_one.trans_le (by
    simpa only [log_exp] using log_le_log (exp_pos _) hH)
  have hd := clockCost_pos hT (by norm_num : (0:ℝ) < 1/16)
  refine ⟨B*c⁻¹*log H*(2+|log c|)*clockCost T (1/16),by positivity,fun s hs q v => ?_⟩
  have hτ := sub_pos.mpr hs.2
  have hfloor := mul_pos hc (rpow_pos_of_pos hτ ((3:ℝ)/2))
  have hy := (hx.1.2.1 s hs).1
  have hY := slice_smooth hx.1.2.2.1 hs
  have hp : ∀ q, 0 < jac (X.x s) q := hx.2 s hs
  have hbij := hy.bijective hY hp
  have hr := hy.rho_periodic hbij
  have hsmooth := rho_smooth hY hp hbij
  have hf := (convolution_hasFDeriv hg hr hsmooth (X.x s q)).differentiableAt
  have ht := hb' H _ hH hfloor _ hy hY
    (fun x => ⟨hm s hs x,hb s hs x⟩) (hh s hs) (X.x s q)
  have hu := ((le_add_of_nonneg_left (inv_pos.mpr hfloor).le).trans ht).trans
    (floor_log_bound hB hc hτ (sub_le_self T hs.1) hl)
  rw [accelDeriv,force_convolution hg hy hY hp hbij,
    fderiv_comp q hf (hY.differentiable (by simp) q),ContinuousLinearMap.comp_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _ hu _

lemma vector_oscillation (hx : Classical K φ X (Ico 0 T)) (q v : E)
    {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 < C)
    (h₀ : ‖DV X 0 q v‖ ≤ B)
    (hb : ∀ s ∈ Ioo 0 T, ‖accelDeriv K X s q v‖ ≤ C*(T-s)^(α-2))
    (hs : s ∈ Ico 0 T) (ht : t ∈ Ico s T) :
    ‖A X t q v - A X s q v‖ ≤ travelCost T B C α*(T-s)^α :=
  travel_bound (y := fun u => A X u q v) (v := fun u => DV X u q v) (a := fun u => accelDeriv K X u q v)
    hs.1 ht.1 ht.2 hα hC
    ((cont_time hx.1.continuous_A q).clm_apply (continuousOn_const (c := v)))
    ((cont_time hx.1.continuous_DV q).clm_apply (continuousOn_const (c := v)))
    (fun _ hu => hx.1.deriv_A hu q v) (fun _ hu => hx.1.deriv_DV hu q v) h₀ hb

theorem first_oscillation (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 T))
    (hT : 0 < T) (hC : 0 < C)
    (hb : ∀ s ∈ Ico 0 T, ∀ q v,
      ‖accelDeriv K X s q v‖ ≤ C*(T-s)^(-(25:ℝ)/16)*‖A X s q v‖) :
    ∃ D : ℝ, 0 < D ∧ ∀ q v, ‖v‖ = 1 → ∀ s ∈ Ico 0 T, ∀ t ∈ Ico s T,
      ‖A X t q v - A X s q v‖ ≤ D*(T-s)^((1:ℝ)/16) := by
  obtain ⟨M,hM,hm⟩ := stretch_bound hg hφ hx
  have h0 := left_mem_Ico.mpr hT
  obtain ⟨B,hB⟩ := (hx.1.2.1 0 h0).2.1.derivative.bounded
    ((slice_smooth hx.1.2.2.2.1 h0).continuous_fderiv (by simp))
  have hp := (norm_nonneg _).trans (hB 0)
  have ha : ((1:ℝ)/16) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  refine ⟨_,travelCost_pos hT hp (mul_pos hC hM) ha,fun q v hv s hs t ht => ?_⟩
  apply vector_oscillation hx q v ha (mul_pos hC hM) _ _ hs ht
  · simpa only [hv,mul_one] using (DV X 0 q).le_of_opNorm_le (hB q) v
  intro u hu
  have hu' := Ioo_subset_Ico_self hu
  have hτ := sub_pos.mpr hu.2
  have hy := (A X u q).le_of_opNorm_le (hm u hu' q) v
  rw [hv,mul_one] at hy
  refine (hb u hu' q v).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm,← rpow_add hτ]
  norm_num

end ColdSheet.Three.Approx
