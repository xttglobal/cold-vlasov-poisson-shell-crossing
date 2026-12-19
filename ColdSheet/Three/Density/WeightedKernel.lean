/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.SecondKernel

/-! # A weighted L¹ bound for the second difference of K

The weight is the oscillation factor from subtracting the density at
the target. On the near ball each of the three poles is integrable.
Outside the ball, one more derivative of K makes the tail geometric. -/

noncomputable section
open MeasureTheory Set Filter Real ColdSheet.Three.Geometry
namespace ColdSheet.Three.Density

variable {Γ : Potential} {K : Field} {s M C α : ℝ}

lemma near_shift (hg : IsGreen Γ K) (hM : 0 < M)
    (hb : ∀ z, proj z ≠ 0 → ‖K z‖ ≤ M / td z 0 ^ 2)
    (hs : 0 < s) (k : E) (hk : ‖k‖ ≤ s) :
    (∫ z in disk 0 (2*s), ‖K (z+k)‖ ∂dq) ≤ 64*M*(3*s) := by
  have hin := (integrable_translate_dq hg.2.1 hg.2.2.2.1 k).norm
  have hsub : disk 0 (2*s) ⊆ disk (-k) (3*s) := by
    intro z hz
    change td 0 z ≤ 2*s at hz
    have hu := td_le_norm_sub (-k) 0
    rw [sub_zero,norm_neg] at hu
    change td (-k) z ≤ 3*s
    linarith only [hz,hu,hk,td_triangle (-k) 0 z]
  have he (z : E) : td (-k) z = td (z+k) 0 := by
    rw [td_comm,← norm_wrap,← norm_wrap,sub_neg_eq_add,sub_zero]
  refine (setIntegral_mono_set hin.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall hsub)).trans (near_integral hin hM.le (by positivity) ?_ ?_)
  · intro z hz
    rw [he] at hz
    have h0 : K 0 = 0 := Kernel.self_neg (by simpa using Kernel.odd_kernel hg 0)
    rw [hg.2.1 (z+k) 0 ((td_zero_iff _ _).mp hz),h0,norm_zero]
  · intro z hz
    rw [he] at hz ⊢
    exact hb _ fun h => hz.ne' ((td_zero_iff _ _).mpr (h.trans proj_zero.symm))

lemma weighted_integrable (hg : IsGreen Γ K) (hα : 0 ≤ α) (h : E) :
    Integrable (fun z => td z 0 ^ α * ‖secondDiff K z h‖) dq := by
  have ht : Integrable (fun z => K (z-h)) dq := by
    simpa only [sub_eq_add_neg] using integrable_translate_dq hg.2.1 hg.2.2.2.1 (-h)
  have hd : Integrable (fun z => secondDiff K z h) dq :=
    ((integrable_translate_dq hg.2.1 hg.2.2.2.1 h).add ht).sub
      (hg.2.2.2.1.smul (2:ℝ))
  have hm : Measurable (fun z => td z 0 ^ α) :=
    (continuous_td.comp (continuous_id.prodMk continuous_const)).measurable.pow_const _
  refine hd.norm.bdd_smul 1 hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg (td_nonneg z 0) _)]
  exact Real.rpow_le_one (td_nonneg _ _) (td_le_one _ _) hα

lemma weighted_near (hg : IsGreen Γ K) (hM : 0 < M)
    (hb : ∀ z, proj z ≠ 0 → ‖K z‖ ≤ M / td z 0 ^ 2)
    (hα : 0 < α) (h : E) (hs : 0 < ‖h‖) :
    (∫ z in disk 0 (2*‖h‖), td z 0 ^ α * ‖secondDiff K z h‖ ∂dq) ≤
      768*M*2^α * ‖h‖ * ‖h‖^α := by
  have hi (k : E) := (integrable_translate_dq hg.2.1 hg.2.2.2.1 k).norm
  have hmain : Integrable (fun z => ‖K (z+h)‖ + ‖K (z+ -h)‖ + 2*‖K z‖) dq :=
    ((hi h).add (hi (-h))).add (hg.2.2.2.1.norm.const_mul 2)
  refine (setIntegral_mono_on (weighted_integrable hg hα.le h).integrableOn
    (hmain.const_mul ((2*‖h‖)^α)).integrableOn (disk_meas _ _) ?_).trans ?_
  · intro z hz
    have hu := rpow_le_rpow (td_nonneg z 0) ((td_comm z 0).le.trans hz) hα.le
    refine mul_le_mul hu ?_ (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [sub_eq_add_neg]
      exact norm_add_le _ _
    · rw [norm_smul,Real.norm_of_nonneg zero_le_two]
  have hp : Integrable (fun z => ‖K (z+h)‖ + ‖K (z+ -h)‖) dq := (hi h).add (hi (-h))
  rw [integral_const_mul,integral_add hp.integrableOn
    (hg.2.2.2.1.norm.const_mul 2).integrableOn,integral_add (hi h).integrableOn
    (hi (-h)).integrableOn,integral_const_mul]
  have hx := near_shift hg hM hb hs
  have hz := hx 0 (by simpa only [norm_zero] using hs.le)
  simp only [add_zero] at hz
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (hx h le_rfl) (hx (-h) (norm_neg h).le))
    (mul_le_mul_of_nonneg_left hz zero_le_two)) (by positivity : 0 ≤ (2*‖h‖)^α)).trans_eq ?_
  rw [mul_rpow zero_le_two hs.le]
  ring

lemma weighted_far (hg : IsGreen Γ K) (hC : 0 < C)
    (hb : ∀ z h : E, 2 * ‖h‖ < td z 0 → ‖secondDiff K z h‖ ≤ C * ‖h‖^2 / td z 0 ^ 4)
    (hα : α ∈ Ioo (0:ℝ) 1) (h : E) (hs : 0 < ‖h‖) :
    (∫ z in (disk 0 (2*‖h‖))ᶜ, td z 0 ^ α * ‖secondDiff K z h‖ ∂dq) ≤
      64*C / (1-2^(α-1)) * ‖h‖ * ‖h‖^α := by
  have h0 : 0 < 1 - (2:ℝ)^(α-1) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hα.2))
  refine (far_integral (weighted_integrable hg hα.1.le h)
    (by positivity : 0 ≤ C*‖h‖^2) (mul_pos zero_lt_two hs) hα.2 ?_).trans ?_
  · intro z hz
    rw [td_comm 0 z] at hz ⊢
    have hd := (mul_pos zero_lt_two hs).trans hz
    refine (mul_le_mul_of_nonneg_left (hb _ _ hz) (rpow_nonneg (td_nonneg z 0) α)).trans_eq ?_
    rw [rpow_sub hd,show (4:ℝ) = ↑(4:ℕ) by norm_num,rpow_natCast]
    ring
  refine (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hs (show ‖h‖ ≤ 2*‖h‖ by linarith only [hs])
      (sub_nonpos.mpr hα.2.le)) (by positivity : 0 ≤ 64*(C*‖h‖^2)/(1-2^(α-1)))).trans_eq ?_
  rw [rpow_sub hs,rpow_one]
  field_simp

theorem weighted_kernel (hg : IsGreen Γ K) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : E, (∫ z, td z 0 ^ α * ‖secondDiff K z h‖ ∂dq) ≤
      B * ‖h‖ * ‖h‖^α := by
  obtain ⟨M,hM,hm⟩ := hg.2.2.2.2.2.2.2.2.2.2 0
  obtain ⟨C,hC,hb⟩ := second_kernel hg
  have hk (z) (hz : proj z ≠ 0) : ‖K z‖ ≤ M / td z 0 ^ 2 := by
    simpa only [norm_iteratedFDeriv_zero,Nat.add_zero] using hm z hz
  have h0 : 0 < 1 - (2:ℝ)^(α-1) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hα.2))
  refine ⟨768*M*2^α + 64*C/(1-2^(α-1)),by positivity,?_⟩
  intro h
  by_cases he : h = 0
  · simp [he,secondDiff,two_smul]
  have hs := norm_pos_iff.mpr he
  rw [← integral_add_compl (disk_meas 0 (2*‖h‖)) (weighted_integrable hg hα.1.le h)]
  exact (add_le_add (weighted_near hg hM hk hα.1 h hs)
    (weighted_far hg hC hb hα h hs)).trans_eq (by ring)

end ColdSheet.Three.Density
