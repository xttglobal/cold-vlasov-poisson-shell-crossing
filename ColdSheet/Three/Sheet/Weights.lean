/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Contraction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Both time weights in one estimate
For the increment from r to t the weight is min (t-z) (t-r). The exponent
can be constant up to the time s of agreement. We use only a lower bound
on its slope afterwards. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

def cut (t r z : ℝ) := min (t-z) (t-r)
def cap (h d : ℝ) := min 1 (Real.sqrt h * (1 - Real.log d))

theorem cut_lip (t r : ℝ) : LipschitzWith 1 (cut t r) := by
  have h : LipschitzWith 1 (fun z : ℝ => t - z) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [NNReal.coe_one, one_mul, dist_sub_left, le_refl]
  exact h.min_const (t-r)

theorem weightSup_cut {w : Window} {t r : ℝ} (hst : w.start ≤ t) (hrt : r ≤ t) :
    weightSup w t (cut t r) ≤ t-r := by
  letI : Nonempty (w.interval t) := ⟨⟨t, hst, le_rfl⟩⟩
  refine ciSup_le fun z => ?_
  have hz : (z : ℝ) ≤ t := z.property.2
  rw [cut, abs_of_nonneg (le_min (sub_nonneg.mpr hz) (sub_nonneg.mpr hrt))]
  exact min_le_right _ _

private lemma log_weight {a b g σ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hσ : 0 ≤ σ) (hg : g ≤ σ) (hslope : g ≤ σ * (a-b)) :
    g * r ^ a * (1 - Real.log r) ≤ σ * r ^ b := by
  have hh : g * (1 - Real.log r) ≤ σ * Real.exp (Real.log r * (b-a)) := by
    calc
      _ = g * (-Real.log r) + g := by ring
      _ ≤ σ * (a-b) * (-Real.log r) + σ :=
        add_le_add (mul_le_mul_of_nonneg_right hslope
          (neg_nonneg.mpr (Real.log_nonpos hr.le hr1))) hg
      _ = σ * (Real.log r * (b-a) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hσ
  rw [mul_right_comm g, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, ← mul_add, sub_add_cancel]

theorem cap_ge_sqrt {h d : ℝ} (hh : h ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    Real.sqrt h ≤ cap h d :=
  le_min (Real.sqrt_le_one.mpr hh) (le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (by linarith [Real.log_nonpos hd hd1]))

/-- The log is paid either by the decrease in exponent or by the mixed norm.
The same bound works for every scale above d. -/
theorem lambda_cut {w : Window} {t r d σ : ℝ} (hst : w.start ≤ t)
    (hrt : r ≤ t) (h1 : t-r ≤ 1) (hσ : Real.sqrt (t-r) ≤ σ)
    (ha : AntitoneOn w.α (w.interval t))
    (hslope : ∀ z ∈ w.interval t, cut t r z ≤ σ * (w.α z - w.α t))
    (hd : 0 < d) {ρ : ℝ} (hρ : ρ ∈ Icc d 1) :
    Λ w t (cut t r) ρ ≤ σ * cap (t-r) d * ρ ^ w.α t := by
  have hr := hd.trans_le hρ.1
  have hl := Real.log_nonpos hr.le hρ.2
  have hs := Real.sqrt_nonneg (t-r)
  have hσ0 := hs.trans hσ
  letI : Nonempty (w.interval t) := ⟨⟨t, hst, le_rfl⟩⟩
  have hp : 0 < 1 - Real.log ρ := sub_pos.mpr (lt_of_le_of_lt hl zero_lt_one)
  refine (le_div_iff₀ hp).mp (ciSup_le ?_)
  intro z
  have hz : (z : ℝ) ≤ t := z.property.2
  have hg : 0 ≤ cut t r z := le_min (sub_nonneg.mpr hz) (sub_nonneg.mpr hrt)
  rw [abs_of_nonneg hg]
  apply (le_div_iff₀ hp).mpr
  have hcut : cut t r z ≤ σ * Real.sqrt (t-r) := by
    refine (min_le_right _ _).trans ?_
    exact (Real.mul_self_sqrt (sub_nonneg.mpr hrt)).symm.le.trans
      (mul_le_mul_of_nonneg_right hσ hs)
  unfold cap
  rw [mul_min_of_nonneg _ _ hσ0, min_mul_of_nonneg _ _ (Real.rpow_nonneg hr.le _), mul_one]
  refine le_min (log_weight hr hρ.2 hσ0
    (hcut.trans (mul_le_of_le_one_right hσ0 (Real.sqrt_le_one.mpr h1))) (hslope z z.property)) ?_
  have he := ha z.property (show t ∈ w.interval t from ⟨hst,le_rfl⟩) hz
  calc
    _ ≤ (σ * Real.sqrt (t-r)) * ρ ^ w.α t * (1 - Real.log d) :=
      mul_le_mul (mul_le_mul hcut (Real.rpow_le_rpow_of_exponent_ge hr hρ.2 he)
        (Real.rpow_nonneg hr.le _) (mul_nonneg hσ0 hs))
        (sub_le_sub_left (Real.log_le_log hd hρ.1) _) hp.le
        (mul_nonneg (mul_nonneg hσ0 hs) (Real.rpow_nonneg hr.le _))
    _ = _ := by ring

private theorem power_integral {d a : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : a ≤ 1 / 4) :
    Real.sqrt d * (∫ r in Icc d 1, r ^ (a - 3 / 2 : ℝ)) ≤ 4 * d ^ a := by
  have h0 : 0 < 1/2 - a := by linarith
  have havoid : (0 : ℝ) ∉ uIcc d 1 := by rw [uIcc_of_le hd1]; exact fun h => hd.not_ge h.1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd1,
    integral_rpow (Or.inr ⟨by linarith, havoid⟩), Real.one_rpow,
    show a - 3/2 + 1 = a - 1/2 by ring, ← neg_div_neg_eq, neg_sub, neg_sub,
    ← mul_div_assoc, div_le_iff₀ h0, mul_sub, mul_one, Real.sqrt_eq_rpow,
    ← Real.rpow_add hd, add_sub_cancel]
  have h := Real.rpow_nonneg hd.le a
  have h' := Real.rpow_nonneg hd.le (1/2)
  linarith only [h', mul_le_mul_of_nonneg_left ha h]

/-- The nonlocal integral in Proposition 6. -/
theorem tail_bound {d a M : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ha : a ≤ 1/4)
    (hM : 0 ≤ M) (G : ℝ → ℝ) (hb : ∀ r ∈ Icc d 1, 0 ≤ G r ∧ G r ≤ M * r ^ a) :
    (∫ r in Icc (4*d) 1, G r * Real.sqrt (d/r) / r) ≤ 4 * M * d ^ a := by
  let H := fun r : ℝ => M * Real.sqrt d * r ^ (a - 3 / 2 : ℝ)
  have hH : IntegrableOn H (Icc d 1) := by
    have hcont : ContinuousOn (fun r : ℝ => r ^ (a - 3 / 2 : ℝ)) (Icc d 1) :=
      continuousOn_id.rpow_const fun r hr => Or.inl (hd.trans_le hr.1).ne'
    exact (continuousOn_const.mul hcont).integrableOn_Icc
  have hsub : Icc (4*d) 1 ⊆ Icc d 1 := Icc_subset_Icc_left (by linarith)
  have hnon : 0 ≤ᵐ[volume.restrict (Icc d 1)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact mul_nonneg (mul_nonneg hM (Real.sqrt_nonneg _)) (Real.rpow_nonneg (hd.le.trans hr.1) _)
  refine le_trans (b := ∫ r in Icc (4*d) 1, H r) ?_
    ((setIntegral_mono_set hH hnon (Eventually.of_forall fun _ => @hsub _)).trans ?_)
  · apply integral_mono_of_nonneg _ (hH.mono_set hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hr' := hd.trans_le (hsub hr).1
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hb r (hsub hr)).2 (Real.sqrt_nonneg _)) hr'.le) ?_
      unfold H
      rw [Real.sqrt_div hd.le, Real.sqrt_eq_rpow r,
        show a - 3 / 2 = a - 1 / 2 - 1 by ring, Real.rpow_sub_one hr'.ne',
        Real.rpow_sub hr' a]
      exact le_of_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact div_nonneg (mul_nonneg (hb r (hsub hr)).1 (Real.sqrt_nonneg _))
        (hd.le.trans (hsub hr).1)
  · unfold H
    rw [integral_const_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (power_integral hd hd1 ha) hM).trans_eq (by ring)

end ColdSheet.Three.Sheet
