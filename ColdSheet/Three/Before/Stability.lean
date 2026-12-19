/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Compact
import ColdSheet.Three.Before.ForceEnergy
import ColdSheet.Three.Before.Compare

/-! # Dependence on the initial data on the common smooth interval -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace ColdSheet.Three

private lemma inner_estimate (x v f : E) :
    2*⟪x,v⟫ + 2*⟪v,f⟫ ≤ 2*(‖x‖^2+‖v‖^2)+‖f‖^2 := by
  nlinarith only [real_inner_le_norm x v,real_inner_le_norm v f,
    sq_nonneg (‖x‖-‖v‖),sq_nonneg (‖v‖-‖f‖),sq_nonneg ‖x‖]

lemma error_estimate {x v f : Field} {C : ℝ}
    (hx : Continuous x) (hv : Continuous v) (hf : Continuous f) (hC : 0 ≤ C)
    (h : (∫ q, ‖f q‖^2 ∂dq) ≤ C * ∫ q, ‖x q‖^2 ∂dq) :
    (∫ q, 2*⟪x q,v q⟫ + 2*⟪v q,f q⟫ ∂dq) ≤
      (2+C) * ∫ q, ‖x q‖^2 + ‖v q‖^2 ∂dq := by
  have hi : Integrable (fun q => ‖x q‖^2 + ‖v q‖^2) dq :=
    integrable_dq_cont ((hx.norm.pow 2).add (hv.norm.pow 2))
  have hj : Integrable (fun q => ‖f q‖^2) dq := integrable_dq_cont (hf.norm.pow 2)
  have hk : Integrable (fun q => 2*⟪x q,v q⟫ + 2*⟪v q,f q⟫) dq :=
    integrable_dq_cont ((continuous_const.mul (hx.inner hv)).add (continuous_const.mul (hv.inner hf)))
  have h' := integral_mono hk ((hi.const_mul 2).add hj) (fun q => inner_estimate (x q) (v q) (f q))
  simp only [Pi.add_apply] at h'
  rw [integral_add (hi.const_mul _) hj,integral_const_mul] at h'
  rw [add_mul]
  refine h'.trans (add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left ?_ hC)))
  exact integral_mono (integrable_dq_cont (hx.norm.pow 2)) hi
    (fun q => le_add_of_nonneg_right (sq_nonneg _))

variable {Γ φ ψ : Potential} {K : Field} {X Y : Sheet} {S T U M : ℝ}

theorem motionStability (hg : IsGreen Γ K)
    (hx : LocalMotion K X S) (hy : LocalMotion K Y U)
    (hT : T ∈ Ico 0 S) (hT' : T ∈ Ico 0 U) (hM : 0 ≤ M)
    (hX : ∀ t ∈ Icc 0 T, ∀ x, rho (X.x t) x ≤ M ∧
      ‖fderiv ℝ (convolution K (rho (X.x t))) x‖ ≤ M)
    (hY : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (convolution K (rho (Y.x t))) x‖ ≤ M) :
    (∫ q, ‖X.x T q - Y.x T q‖^2 + ‖X.v T q - Y.v T q‖^2 ∂dq) ≤
      Real.exp ((2 + 12*M^2)*T) * (∫ q, ‖X.x 0 q - Y.x 0 q‖^2 + ‖X.v 0 q - Y.v 0 q‖^2 ∂dq) := by
  let x := fun t q => X.x t q-Y.x t q
  let v := fun t q => X.v t q-Y.v t q
  let f := fun t q => F K (X.x t) q-F K (Y.x t) q
  let G := fun t q => ‖x t q‖^2+‖v t q‖^2
  let H := fun t q => 2*⟪x t q,v t q⟫ + 2*⟪v t q,f t q⟫
  let D := Icc 0 T ×ˢ (univ : Set E)
  have sx : D ⊆ Ico 0 S ×ˢ univ := prod_mono_left (Icc_subset_Ico_right hT.2)
  have sy : D ⊆ Ico 0 U ×ˢ univ := prod_mono_left (Icc_subset_Ico_right hT'.2)
  have cx : ContinuousOn (Function.uncurry x) D :=
    (hx.2.1.continuousOn.mono sx).sub (hy.2.1.continuousOn.mono sy)
  have cv : ContinuousOn (Function.uncurry v) D :=
    (hx.2.2.1.continuousOn.mono sx).sub (hy.2.2.1.continuousOn.mono sy)
  have cf : ContinuousOn (Function.uncurry f) D :=
    (hx.smooth_force.continuousOn.mono sx).sub (hy.smooth_force.continuousOn.mono sy)
  have cg : ContinuousOn (Function.uncurry G) D := (cx.norm.pow 2).add (cv.norm.pow 2)
  have ch : ContinuousOn (Function.uncurry H) D :=
    (continuousOn_const.mul (cx.inner cv)).add (continuousOn_const.mul (cv.inner cf))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) (q : E) : HasDerivAt (fun s => G s q) (H t q) t := by
    have htx := Icc_subset_Ico_right hT.2 (Ioo_subset_Icc_self ht)
    have hty := Icc_subset_Ico_right hT'.2 (Ioo_subset_Icc_self ht)
    have dx : HasDerivAt (fun s => x s q) (v t q) t :=
      (((hx.1 t htx).2.2 q).hasDerivAt (Ico_mem_nhds ht.1 htx.2)).sub
        (((hy.1 t hty).2.2 q).hasDerivAt (Ico_mem_nhds ht.1 hty.2))
    have dv : HasDerivAt (fun s => v s q) (f t q) t :=
      ((hx.2.2.2.1 t htx q).2.hasDerivAt (Ico_mem_nhds ht.1 htx.2)).sub
        ((hy.2.2.2.1 t hty q).2.hasDerivAt (Ico_mem_nhds ht.1 hty.2))
    exact dx.norm_sq.add dv.norm_sq
  have hle (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (∫ q, H t q ∂dq) ≤ (2+12*M^2)*(∫ q, G t q ∂dq) := by
    have ht' := Ioo_subset_Icc_self ht
    have hs := Icc_subset_Ico_right hT.2 ht'
    have hu := Icc_subset_Ico_right hT'.2 ht'
    have hmap : ∀ q : E, (t,q) ∈ D := fun _ => ⟨ht',mem_univ _⟩
    apply error_estimate (x := x t) (v := v t) (f := f t)
      (cx.comp_continuous (continuous_const.prodMk continuous_id) hmap)
      (cv.comp_continuous (continuous_const.prodMk continuous_id) hmap)
      (cf.comp_continuous (continuous_const.prodMk continuous_id) hmap) (by positivity)
    exact force_energy hg (hx.1 t hs).1 (slice_smooth hx.2.1 hs) (hx.2.2.2.2 t hs)
      (hy.1 t hu).1 (slice_smooth hy.2.1 hu) (hy.2.2.2.2 t hu)
      hM (fun z => (hX t ht' z).1) (fun z => (hX t ht' z).2) (hY t ht')
  exact compare_error hT.1 cg ch hd hle

theorem classicalStability (hg : IsGreen Γ K)
    (hx : Classical K φ X (Ico 0 S)) (hy : Classical K ψ Y (Ico 0 U))
    (hT : T ∈ Ico 0 S) (hT' : T ∈ Ico 0 U) (hM : 0 ≤ M)
    (hX : ∀ t ∈ Icc 0 T, ∀ x, rho (X.x t) x ≤ M ∧
      ‖fderiv ℝ (convolution K (rho (X.x t))) x‖ ≤ M)
    (hY : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (convolution K (rho (Y.x t))) x‖ ≤ M) :
    (∫ q, ‖X.x T q - Y.x T q‖^2 + ‖X.v T q - Y.v T q‖^2 ∂dq) ≤
      Real.exp ((2 + 12*M^2)*T) * (∫ q, ‖X.x 0 q - Y.x 0 q‖^2 + ‖X.v 0 q - Y.v 0 q‖^2 ∂dq) :=
  motionStability hg hx.motion hy.motion hT hT' hM hX hY

end ColdSheet.Three
