/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Force
import ColdSheet.Three.Volume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ColdSheet.Three.Pullback
import ColdSheet.Three.Kernel.Basic
import ColdSheet.Three.Limit.Compactness
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Passing the acceleration to the limit by uniform integrability

All arguments are made with a fixed observation label. The null sets in time
are allowed to depend on it, as required in Section 2. -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology ENNReal
namespace ColdSheet.Three.Limit
variable {K : Field} {Γ χ φ : Potential} {X : Sheet} {T : ℝ}
    {Z : ℕ → Sheet} {e : ℕ → ℝ}

def pairKernel (K : Field) (X : Sheet) (q : E) (z : ℝ × E) : E :=
  K (X.x z.1 q - X.x z.1 z.2)

theorem torus_singleton (x : Torus) : torusVolume {x} = 0 := by
  have ht : dq {rep x} = 0 := dq_ac (measure_singleton _)
  rw [dq,Measure.map_apply measurable_rep (measurableSet_singleton _)] at ht
  apply measure_mono_null _ ht
  exact singleton_subset_iff.mpr (mem_preimage.mpr (mem_singleton _))

theorem ae_off_diagonal (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (ha : ∀ᵐ t ∂volume.restrict (Icc 0 T), spatial (law X t) ≪ torusVolume) (q : E) :
    ∀ᵐ z ∂labelsTime T, proj (X.x z.1 q - X.x z.1 z.2) ≠ 0 := by
  let P := fun z : ℝ × E =>
    proj (X.x (clampTime T z.1) q - X.x (clampTime T z.1) z.2)
  have hx := continuous_on_clamp hT (regularity_continuousOn_x hr)
  have hp : Continuous P :=
    continuous_proj.comp ((hx.comp (continuous_fst.prodMk continuous_const)).sub hx)
  have h : ∀ᵐ z ∂labelsTime T, P z ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq hp continuous_const).measurableSet.compl).mpr
    filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t hat ht
    have hn : spatial (law X t) {proj (X.x t q)} = 0 :=
      hat (torus_singleton _)
    rw [spatial_law hr ht, Measure.map_apply (f := fun p => proj (X.x t p))
      (continuous_proj.comp (hr.2.1 t ht).continuous).measurable (measurableSet_singleton _)] at hn
    rw [ae_iff]
    simp only [P,clamp_eq ht,proj_sub,not_not,sub_eq_zero]
    exact measure_mono_null (fun p h => Eq.symm h) hn
  have hs : ∀ᵐ z ∂labelsTime T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h,hs] with z hz ht
  simpa only [P,clamp_eq ht] using hz

theorem pair_tendsto (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hx : Converges Z X T)
    (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (ha : ∀ q, ∀ᵐ z ∂labelsTime T, proj (X.x z.1 q - X.x z.1 z.2) ≠ 0) (q : E) :
    ∀ᵐ z ∂labelsTime T, Tendsto (fun n => pairKernel (softened K χ (e n)) (Z n) q z)
      atTop (𝓝 (pairKernel K X q z)) := by
  have hs : ∀ᵐ z ∂labelsTime T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ha q,hs] with z hz ht
  have hu := Kernel.avg_smooth_zero
    ((continuous_proj.continuousAt.eventually_ne hz).mono (fun _ h => Kernel.smooth_off hg h)) hχ
  have hlim := hu.continuousAt.tendsto.comp
    (he0.prodMk_nhds ((hx.position ht q).sub (hx.position ht z.2)))
  simp only [uncurry,comp_def,Kernel.avg_zero hχ] at hlim
  exact hlim.congr (fun n => by rw [pairKernel,Kernel.avg_pos (he n)])

theorem pair_integral {q : E} (hint : Integrable (pairKernel K X q) (labelsTime T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ z in Icc 0 t ×ˢ univ, pairKernel K X q z ∂labelsTime T) =
      ∫ s in (0:ℝ)..t, F K (X.x s) q := by
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hμ : (labelsTime T).restrict (Icc 0 t ×ˢ univ) = labelsTime t := by
    rw [labelsTime, ← Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_restrict_of_subset hsub]
  rw [hμ,intervalIntegral.integral_of_le ht.1,restrict_Ioc_eq_restrict_Icc]
  have h' : Integrable (pairKernel K X q) (labelsTime t) := hμ ▸ hint.restrict
  exact integral_prod _ h'

theorem force_primitive (hT : 0 ≤ T) (hx : Converges Z X T)
    (hs : ∀ n, SoftSheet K χ (e n) φ (Z n) T)
    (q : E) (hlim : ∀ᵐ z ∂labelsTime T,
      Tendsto (fun n => pairKernel (softened K χ (e n)) (Z n) q z)
        atTop (𝓝 (pairKernel K X q z)))
    (hui : UniformIntegrable (fun n => pairKernel (softened K χ (e n)) (Z n) q) 1 (labelsTime T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    X.v t q - X.v 0 q = ∫ s in (0:ℝ)..t, F K (X.x s) q := by
  have hint := hui.memLp_of_ae_tendsto hlim
  have hi := memLp_one_iff_integrable.mp hint
  have hi' (n : ℕ) := memLp_one_iff_integrable.mp (hui.memLp n)
  have hl := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui.1 hint hui.2.1 hlim
  have htend := tendsto_setIntegral_of_L1' _ hi.aestronglyMeasurable
    (Eventually.of_forall hi') hl (Icc 0 t ×ˢ univ)
  rw [pair_integral hi ht] at htend
  refine tendsto_nhds_unique ((hx.speed ht q).sub (hx.speed (left_mem_Icc.mpr hT) q))
    (htend.congr ?_)
  intro n
  rw [pair_integral (hi' n) ht]
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have hd := (hs n).2.2.2.2
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
  · exact fun s h => ((hd s (hsub h) q).2.mono hsub).continuousWithinAt
  · exact fun s h => (hd s (hsub (Ioo_subset_Icc_self h)) q).2.hasDerivAt
      (Icc_mem_nhds h.1 (h.2.trans_le ht.2))
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact (hi' n).integral_prod_left.mono_measure (Measure.restrict_mono hsub le_rfl)

theorem sheetEq_of_uniformIntegrable (hg : IsGreen Γ K) (hχ : Mollifier χ) (hT : 0 ≤ T)
    (hx : Converges Z X T)
    (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hs : ∀ n, SoftSheet K χ (e n) φ (Z n) T)
    (ha : ∀ q, ∀ᵐ z ∂labelsTime T, proj (X.x z.1 q - X.x z.1 z.2) ≠ 0)
    (hui : ∀ q, UniformIntegrable (fun n => pairKernel (softened K χ (e n)) (Z n) q) 1
      (labelsTime T)) : SheetEq K X (Icc 0 T) := by
  intro q
  have hl := pair_tendsto hg hχ hx he he0 ha q
  have hi := memLp_one_iff_integrable.mp ((hui q).memLp_of_ae_tendsto hl)
  have hF : IntervalIntegrable (fun t => F K (X.x t) q) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi.integral_prod_left
  have hd := hF.ae_hasDerivAt_integral
  rw [uIcc_of_le hT] at hd
  filter_upwards [hi.prod_right_ae,ae_restrict_of_ae hd,
    show ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T by
      rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo] with t ha' hd' ht
  refine ⟨ha', ((hd' (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hT)).add_const (X.v 0 q)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s h
  exact sub_eq_iff_eq_add.mp (force_primitive hT hx hs q hl (hui q) h)

end ColdSheet.Three.Limit
