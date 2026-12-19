/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Cells
import ColdSheet.Three.Before.Periodic
import ColdSheet.Rank2.Scalar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A comparison principle for smooth curves of periodic, nonnegative errors -/
noncomputable section
open Set Filter MeasureTheory Real ColdSheet.Rank2
open scoped Topology ContDiff
namespace ColdSheet.Three

theorem Periodic3.zero_of_ae {f : Potential} (hp : Periodic3 f) (hc : Continuous f)
    (h : f =ᵐ[dq] 0) : f = 0 := by
  rw [dq_cell] at h
  have h' : ∀ᵐ q ∂volume, q ∈ cell → f q = 0 := ae_imp_of_ae_restrict h
  have h'' : ∀ᵐ q ∂volume, ∀ a : periods, (a : E) + q ∈ cell → f ((a : E) + q) = 0 :=
    ae_all_iff.mpr fun a => (measurePreserving_add_left volume (a : E)).quasiMeasurePreserving.ae h'
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hc continuous_zero
  filter_upwards [h''] with q hq
  obtain ⟨a,ha,_⟩ := translate_cell q
  exact (hp q ((a : E)+q) (by rw [proj_add,show proj a = 0 from a.property,zero_add])).trans
    (hq a ha)

variable {G H : ℝ → Potential} {T : ℝ}

private lemma integrable_slice (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) : Integrable (G s) dq :=
  integrable_dq_cont (hG.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hs,mem_univ _⟩))

lemma continuous_error (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun t => ∫ q, G t q ∂dq) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    (hG.mono (prod_mono_right (subset_univ _)))
  exact continuousOn_of_dominated (F := G) (bound := fun _ => C)
    (fun _ hs => (integrable_slice hG hs).aestronglyMeasurable)
    (fun t ht => ae_mem_cube.mono fun q hq => hC (t,q) ⟨ht,hq⟩) (integrable_const _)
    (Eventually.of_forall fun q => hG.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hs => ⟨hs,mem_univ q⟩))

lemma derivative_error (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ))
    (hd : ∀ t ∈ Ioo 0 T, ∀ q, HasDerivAt (fun s => G s q) (H t q) t)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ q, G s q ∂dq) (∫ q, H t q ∂dq) t := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    (hH.mono (prod_mono_right (subset_univ _)))
  have hev : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (G s) dq :=
    Eventually.mono (Icc_mem_nhds ht.1 ht.2) fun s hs => (integrable_slice hG hs).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := H)
    (bound := fun _ => C) (Ioo_mem_nhds ht.1 ht.2) hev (integrable_slice hG (Ioo_subset_Icc_self ht))
    (integrable_slice hH (Ioo_subset_Icc_self ht)).aestronglyMeasurable
    (ae_mem_cube.mono fun q hq s hs => hC (s,q) ⟨Ioo_subset_Icc_self hs,hq⟩)
    (integrable_const _) (Eventually.of_forall fun q s hs => hd s hs q)).2

private lemma exp_comparison {g h : ℝ → ℝ} {C : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn g (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (h t) t)
    (hle : ∀ t ∈ Ioo 0 T, h t ≤ C*g t) : g T ≤ exp (C*T)*g 0 := by
  have h' (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => exp (-C*s)*g s) (exp (-C*t)*(h t-C*g t)) t := by
    refine ((((hasDerivAt_id' t).const_mul (-C)).exp).mul (hd t ht)).congr_deriv ?_
    ring
  have he := le_of_deriv_nonpos hT
    ((continuousOn_const.mul continuousOn_id).rexp.mul hc) h'
    (fun t ht => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (hle t ht)))
  change exp (-C*T)*g T ≤ exp (-C*0)*g 0 at he
  rw [mul_zero,exp_zero,one_mul,neg_mul,exp_neg] at he
  exact (inv_mul_le_iff₀ (exp_pos _)).mp he

theorem compare_error {C : ℝ} (hT : 0 ≤ T)
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ))
    (hd : ∀ t ∈ Ioo 0 T, ∀ q, HasDerivAt (fun s => G s q) (H t q) t)
    (hle : ∀ t ∈ Ioo 0 T, (∫ q, H t q ∂dq) ≤ C * (∫ q, G t q ∂dq)) :
    (∫ q, G T q ∂dq) ≤ exp (C*T) * ∫ q, G 0 q ∂dq :=
  exp_comparison hT (continuous_error hG) (fun _ ht => derivative_error hG hH hd ht) hle

end ColdSheet.Three
