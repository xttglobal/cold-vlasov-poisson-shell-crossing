/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Variation
import ColdSheet.Three.Sheet.Primitive
import ColdSheet.Three.Kernel.Periodic
import ColdSheet.Three.Force

/-! # Removing the auxiliary softening on a fixed trajectory

Only convergence of each weighted integral is needed for uniqueness. Its
dominating function is the inverse square of the torus distance. The odd
representatives vanish identically at coincidences. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

variable {Γ χ : Potential} {K : Field} {a t r : ℝ} {X : Sheet}

def invSq (X : Sheet) (q : E) (z : ℝ × E) : ℝ := (td (separation X q z) 0 ^ 2)⁻¹

private theorem at_lattice (hg : IsGreen Γ K) (hχ : Mollifier χ)
    {x : E} (hx : proj x = 0) {ε : ℝ} (he : 0 < ε) :
    softened K χ ε x = 0 ∧ K x = 0 := by
  have heq := hx.trans proj_zero.symm
  have h := Kernel.periodic_avg hg.2.1 χ ε x 0 heq
  rw [← Kernel.avg_pos he,Kernel.softened_zero hg hχ] at h
  exact ⟨h,(hg.2.1 _ _ heq).trans (Kernel.self_neg (by simpa using Kernel.odd_kernel hg 0))⟩

theorem softened_converges (hg : IsGreen Γ K) (hχ : Mollifier χ) (x : E) :
    Tendsto (fun ε => softened K χ ε x) (𝓝[>] 0) (𝓝 (K x)) := by
  by_cases h : proj x = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    have hh := at_lattice hg hχ h he
    exact hh.2.trans hh.1.symm
  exact Kernel.tendsto_softened hg hχ h

theorem softened_majorant (hg : IsGreen Γ K) (hχ : Mollifier χ) (hs : SoftBounds K χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x, ‖softened K χ ε x‖ ≤ C * (td x 0 ^ 2)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := hs.2 0
  refine ⟨C,hC,fun ε he x => ?_⟩
  by_cases hx : proj x = 0
  · rw [(at_lattice hg hχ hx he.1).1,norm_zero]
    exact mul_nonneg hC.le (inv_nonneg.mpr (sq_nonneg _))
  have hd : 0 < td x 0 := by
    obtain ⟨y,hy,hp⟩ := Kernel.centered_rep x
    have ht : td x 0 = ‖y‖ := by
      change torusDist (proj x) _ = _
      rw [← hp]
      exact hy
    rw [ht]
    exact norm_pos_iff.mpr (fun h => hx (hp.symm.trans (by rw [h,proj_zero])))
  have hm := hb ε he x
  rw [norm_iteratedFDeriv_zero,Nat.add_zero] at hm
  rw [← div_eq_mul_inv]
  exact hm.trans (div_le_div_of_nonneg_left hC.le (pow_pos hd 2)
    (pow_le_pow_left₀ hd.le (le_add_of_nonneg_left he.1.le) 2))

theorem consistency (hg : IsGreen Γ K) (hχ : Mollifier χ) (hs : SoftBounds K χ)
    (hx : Regularity X (Icc a t)) (he : SheetEq K X (Icc a t))
    (hr : r ∈ Icc a t) (q : E) (hint : Integrable (invSq X q) (windowMeasure (Icc a t))) :
    Tendsto (fun ε => weighted (softened K χ ε) X (Icc a t) (cut t r) q) (𝓝[>] 0)
      (𝓝 (X.x t q - ((t-r) • X.v a q + X.x r q))) := by
  obtain ⟨C,hC,hbound⟩ := softened_majorant hg hχ hs
  let μ := windowMeasure (Icc a t)
  let G := fun (L : Field) (z : ℝ × E) => cut t r z.1 • L (separation X q z)
  let B := fun z => ((t-r)*C) * invSq X q z
  have hmeas (L : Field) (hL : Measurable L) : AEStronglyMeasurable (G L) μ := by
    have hm : AEMeasurable (separation X q) μ := by
      rw [show μ = _ from window_restrict (Icc a t)]
      exact (continuous_separation hx q).aemeasurable (measurableSet_Icc.prod isCompact_cube.measurableSet)
    exact (((cut_lip t r).continuous.comp continuous_fst).measurable.aemeasurable.smul
      (hL.comp_aemeasurable hm)).aestronglyMeasurable
  have hlim (z : ℝ × E) : Tendsto (fun ε => G (softened K χ ε) z) (𝓝[>] 0) (𝓝 (G K z)) :=
    tendsto_const_nhds.smul (softened_converges hg hχ _)
  have hm : ∀ᵐ z ∂μ, ∀ ε ∈ Ioc (0:ℝ) 1, ‖G (softened K χ ε) z‖ ≤ B z := by
    have hz : ∀ᵐ z ∂μ, z ∈ Icc a t ×ˢ cube := by
      rw [show μ = _ from window_restrict (Icc a t)]
      exact ae_restrict_mem (measurableSet_Icc.prod isCompact_cube.measurableSet)
    filter_upwards [hz] with z hz'
    intro ε hε
    have hcut : 0 ≤ cut t r z.1 := le_min (sub_nonneg.mpr hz'.1.2) (sub_nonneg.mpr hr.2)
    rw [show B z = (t-r) * (C * invSq X q z) by unfold B; ring]
    unfold G
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hcut]
    exact mul_le_mul (min_le_right _ _) (hbound ε hε _) (norm_nonneg _) (sub_nonneg.mpr hr.2)
  have hB : Integrable B μ := hint.const_mul _
  have hi : Integrable (G K) μ :=
    hB.mono' (hmeas K hg.measurable) (hm.mono fun z hz => le_of_tendsto (hlim z).norm
      (eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)) hz))
  have hh : (∫ z, G K z ∂μ) = X.x t q - ((t-r) • X.v a q + X.x r q) := by
    have hfi := hi.integral_prod_left
    have heq (v : ℝ) : (∫ p, G K (v,p) ∂dq) = cut t r v • F K (X.x v) q :=
      integral_smul (μ := dq) (cut t r v) (fun p => K (X.x v q - X.x v p))
    rw [show μ = (volume.restrict (Icc a t)).prod dq from rfl, integral_prod _ hi]
    simp_rw [heq] at hfi ⊢
    exact weighted_primitive hx he hr q hfi
  rw [← hh]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB
    (Eventually.of_forall hlim)
  · filter_upwards [self_mem_nhdsWithin] with ε hε using
      hmeas _ (hs.1 ε hε).continuous.measurable
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with ε hε
    exact hm.mono fun _ hz => hz ε hε

end ColdSheet.Three.Sheet
