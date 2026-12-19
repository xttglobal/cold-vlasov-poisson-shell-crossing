/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Compactness
import ColdSheet.Three.Statement
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Construct the limiting sheet and control every small softening -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace ColdSheet.Three.Limit
variable {T L B β C θ δ : ℝ} {X : Sheet} {K : Field} {φ χ : Potential}

theorem regularity_of_smooth (hT : 0 < T) (h : SmoothSheet K φ X (Icc 0 T))
    (hL : 0 ≤ L) (hv : velocityBound X T L) : Regularity X (Icc 0 T) := by
  have hf := h.2.2.1
  refine ⟨h.2.1,?_,?_,L,hL,hv⟩
  · intro t ht
    have hc : ContDiff ℝ ∞ (X.x t) :=
      hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,mem_univ _⟩)
    exact hc.differentiable (by simp)
  · have hd := hf.continuousOn_fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
      (by simp)
    refine (hd.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr ?_
    rintro ⟨t,q⟩ hz
    have h1 := (hf.differentiableOn (by simp) (t,q) hz).hasFDerivWithinAt
    exact (h1.comp_hasFDerivAt q (hasFDerivAt_prodMk_right t q)
      (Eventually.of_forall (fun _ => ⟨hz.1,mem_univ _⟩))).fderiv

private lemma half_sq {ε : ℝ} (h : 0 ≤ ε) (θ : ℝ) : (ε ^ (θ/2))^2 = ε^θ := by
  rw [← Real.rpow_mul_natCast h]
  norm_num

/-- Pairwise position comparison before taking a limit, with the larger
of the two softenings placed first. -/
def PositionEstimate (K : Field) (χ φ : Potential) (T θ C δ : ℝ) : Prop :=
  ∀ ε ∈ Ioc (0:ℝ) δ, ∀ Y, SoftSheet K χ ε φ Y T →
    ∀ e ∈ Ioc (0:ℝ) ε, ∀ Z, SoftSheet K χ e φ Z T →
      ∀ t ∈ Icc 0 T, ∀ q, ‖Y.x t q - Z.x t q‖ ≤ C * ε^θ

theorem rate_of_convergence {e : ℕ → ℝ} {Z : ℕ → Sheet} (hT : 0 < T)
    (hL : 0 ≤ L) (hθ : 0 < θ) (hδ : 0 < δ)
    (hex : ∀ ε ∈ Ioc (0:ℝ) δ, ∃ Y, SoftSheet K χ ε φ Y T)
    (hl : ∀ ε ∈ Ioc (0:ℝ) δ, ∀ Y, SoftSheet K χ ε φ Y T → velocityBound Y T L)
    (hc : PositionEstimate K χ φ T θ C δ)
    (he : ∀ n, e n ∈ Ioc (0:ℝ) δ) (he0 : Tendsto e atTop (𝓝 0))
    (hs : ∀ n, SoftSheet K χ (e n) φ (Z n) T) (hx : Converges Z X T) :
    SoftRate K χ φ X T θ (max C (2*C+2*L)) := by
  have hu : Tendsto (fun ε : ℝ => 2 * ε ^ (θ/2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using (h0.rpow_const_nhds_zero (half_pos hθ)).const_mul 2
  filter_upwards [Ioc_mem_nhdsGT hδ, hu.eventually (gt_mem_nhds hT)] with ε hε hsmall
  refine ⟨hex ε hε,?_⟩
  intro Y hY t ht q
  have hn : ∀ᶠ n in atTop, e n ∈ Ioc (0:ℝ) ε :=
    (he0.eventually (gt_mem_nhds hε.1)).mono fun n h => ⟨(he n).1,h.le⟩
  constructor
  · apply le_of_tendsto (tendsto_const_nhds.sub (hx.position ht q)).norm
    filter_upwards [hn] with n hne
    exact (hc ε hε Y hY _ hne _ (hs n) t ht q).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _))
  · apply le_of_tendsto (tendsto_const_nhds.sub (hx.speed ht q)).norm
    filter_upwards [hn] with n hne
    have hpos := Real.rpow_pos_of_pos hε.1 (θ/2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C (2*C+2*L)) hpos.le)
    refine velocity hpos hsmall.le hL hY.2.1 (hs n).2.1
      (fun _ ha _ hb => (hl ε hε Y hY).time ha hb)
      (fun _ ha _ hb => (hl _ (he n) _ (hs n)).time ha hb) ?_ ht q
    rw [half_sq hε.1.le]
    exact hc ε hε Y hY _ hne _ (hs n)

theorem soft_limit (hT : 0 < T) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hβ : 0 < β) (hθ : 0 < θ) (hδ : 0 < δ)
    (hex : ∀ ε ∈ Ioc (0:ℝ) δ, ∃ Y, SoftSheet K χ ε φ Y T)
    (hl : ∀ ε ∈ Ioc (0:ℝ) δ, ∀ Y, SoftSheet K χ ε φ Y T → velocityBound Y T L)
    (ha : ∀ ε ∈ Ioc (0:ℝ) δ, ∀ Y, SoftSheet K χ ε φ Y T →
      ∀ t ∈ Icc 0 T, HolderBound (A Y t) β B)
    (hc : PositionEstimate K χ φ T θ C δ) :
    ∃ (X : Sheet) (e : ℕ → ℝ) (Z : ℕ → Sheet),
      Initial φ X ∧ Regularity X (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, HolderBound (A X t) β B) ∧
      (∀ n, e n ∈ Ioc (0:ℝ) δ) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ n, SoftSheet K χ (e n) φ (Z n) T) ∧ Converges Z X T ∧
      SoftRate K χ φ X T θ (max C (2*C+2*L)) := by
  have hu : Tendsto (fun ε : ℝ => 2 * ε ^ (θ/2)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).rpow_const_nhds_zero (half_pos hθ)).const_mul 2
  have hsm : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) δ ∧ 2 * ε ^ (θ/2) < T :=
    Eventually.and (Ioc_mem_nhdsGT hδ) ((hu.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hT))
  obtain ⟨δ',hδ',hle⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsm
  obtain ⟨e,hanti,hpos,he0⟩ := exists_seq_strictAnti_tendsto' (show 0 < δ' from hδ')
  have he : ∀ n, e n ∈ Ioc (0:ℝ) δ := fun n => (hle (hpos n)).1
  choose Z hs using fun n => hex (e n) (he n)
  have hb (n : ℕ) := hl _ (he n) _ (hs n)
  obtain ⟨X,hi,hr,_,hh,hz⟩ := compactness (Z := Z) (r := fun n => (e n) ^ (θ/2))
    hT.le hC hL hB hβ (fun n => Real.rpow_pos_of_pos (he n).1 _)
    (fun n => (hle (hpos n)).2.le) (he0.rpow_const_nhds_zero (half_pos hθ))
    (φ := φ) (fun n => (hs n).1) (fun n => regularity_of_smooth hT (hs n) hL (hb n)) hb
    (fun n => ha _ (he n) _ (hs n)) (by
      intro n m hnm
      rw [half_sq (he n).1.le]
      exact hc _ (he n) _ (hs n) _ ⟨(he m).1,hanti.antitone hnm⟩ _ (hs m))
  exact ⟨X,e,Z,hi,hr,hh,he,he0,hs,hz,
    rate_of_convergence hT hL hθ hδ hex hl hc he he0 hs hz⟩
end ColdSheet.Three.Limit
