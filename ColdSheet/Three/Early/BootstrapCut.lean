/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.BootstrapData

/-! # The deformation increment with its free velocity removed -/
noncomputable section
open Set Filter
namespace ColdSheet.Three.Early
open Sheet
variable {Γ χ φ : Potential} {K : Field} {R Y : Sheet} {w : Window}
  {t r u T B b ε C σ : ℝ}

private lemma norm_from_scaled {P : Mat} {g : ℝ} (hB : 0 < B) (hb : 0 < b) (hg : 0 ≤ g)
    (h : ∀ v : E, ‖v‖ ≤ b/B → ‖P v‖ ≤ b/2*g) : ‖P‖ ≤ B/2*g := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hr := div_pos hb hB
  have hh := h ((b/B) • v) (by rw [norm_smul,Real.norm_of_nonneg hr.le,hv,mul_one])
  rw [map_smul,norm_smul,Real.norm_of_nonneg hr.le] at hh
  exact le_of_mul_le_mul_left (hh.trans_eq (by field_simp)) hr

def remainder (Y : Sheet) (w : Window) (t r : ℝ) (p q : E) : Mat :=
  (A Y t p - A Y t q) - (A Y r p - A Y r q) -
    (t-r) • (DV Y w.start p - DV Y w.start q)

theorem remainder_estimate (hg : IsGreen Γ K) (hχ : Mollifier χ) (he : ε ∈ Ioc (0:ℝ) 1)
    (hs : 0 ≤ w.start) (hT : 0 < T) (hu : u ≤ T)
    (hy : SoftSheet K χ ε φ Y T) (hm : MapClass R Y w u)
    (hB : 0 < B) (hB' : w.BStar ≤ B) (hC : 0 ≤ C)
    (ha : w.aMax ≤ 1/4) (hσ : 20*C*σ ≤ 1)
    (h1 : u-w.start ≤ 1) (hshort : (u-w.start)^(1/4:ℝ) ≤ σ)
    (hslope : ∀ t ∈ w.interval u, ∀ z ∈ w.interval t,
      cut t w.start z ≤ σ * (w.α z - w.α t))
    (hlin : LinearEstimate K χ R w ε C) (hmi : Mixed Y w u B)
    (ht : t ∈ w.interval u) (hr : r ∈ w.interval t) (p q : E) :
    ‖remainder Y w t r p q‖ ≤ B/2 * gain (w.α t) (t-r) (td p q) := by
  have hh := gain_nonneg (a := w.α t) (h := t-r) (td_nonneg p q) (td_le_one p q)
  by_cases hd : 0 < td p q
  swap
  · have hpt := (Geometry.td_zero_iff p q).mp
      (le_antisymm (le_of_not_gt hd) (td_nonneg _ _))
    have hpA (z) (hz : z ∈ w.interval u) : A Y z p = A Y z q :=
      Geometry.lift_deriv (hm.2.1.1 z hz).1 _ _ hpt
    have hpV : DV Y w.start p = DV Y w.start q :=
      Geometry.periodic_deriv (hm.2.1.1 _ (left_mem_Icc.mpr hm.1.1)).2.1 _ _ hpt
    simp only [remainder,hpA t ht,hpA r ⟨hr.1,hr.2.trans ht.2⟩,hpV,sub_self,smul_zero,norm_zero]
    positivity
  let b := td p q ^ (1-w.α t)
  have hα := (hm.2.2.2.2.2.2 t ht).1.2.trans ha
  have hb : b ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hd _,Real.rpow_le_one hd.le (td_le_one _ _) (by linarith only [hα])⟩
  refine norm_from_scaled hB hb.1 hh fun v hv => ?_
  have hdata := direction_data he.1 hy hs hu hm ht hr hb hB hB' hv hmi
  have hl : t-r ≤ u-w.start := sub_le_sub ht.2 hr.1
  have hs' := (Real.rpow_le_rpow (sub_nonneg.mpr hr.2) hl
    (by norm_num : (0:ℝ) ≤ 1/4)).trans hshort
  have hsl (z) (hz : z ∈ w.interval t) :
      cut t r z ≤ σ * (w.α z - w.α t) :=
    (min_le_min_left _ (sub_le_sub_left hr.1 t)).trans (hslope t ht z hz)
  have h := linear_cut hlin hdata hC ha hσ hr.2 (hl.trans h1) hs' hsl hd le_rfl
  have hpr := direction_primitive hg hχ he hT hy hs (ht.2.trans hu)
    (mapClass_mono hm ht).2.1 hr
  dsimp only at h
  rw [hpr p v,hpr q v] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [remainder,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_sub]
  abel

end ColdSheet.Three.Early
