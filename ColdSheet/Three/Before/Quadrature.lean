/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Anchor
import ColdSheet.Three.Before.Primitive
import ColdSheet.Three.Density.Continuity

/-! # The twice-integrated deformation equation on compact time intervals -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ColdSheet.Three
open BeforeTime
variable {K : Field} {X : Sheet} {φ : Potential} {T t : ℝ}

lemma Lift.periodic_deriv {Y : Field} (hl : Lift Y) : Periodic3 (fderiv ℝ Y) := by
  intro p q h
  have hz : proj (q-p) = 0 := by rw [proj_sub,h,sub_self]
  have he : (fun x => Y (x + (q-p))) = fun x => Y x + (q-p) :=
    funext fun x => hl.translate x _ hz
  have hd := congrArg (fun f => fderiv ℝ f p) he
  rw [fderiv_comp_add_right,add_comm p,sub_add_cancel,fderiv_add_const] at hd
  exact hd.symm

lemma SmoothSheet.local_holder (h : SmoothSheet K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T)
    {α : ℝ} (hα : α ≤ 1) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 t, HolderBound (A X s) α C := by
  have hs : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hh := Density.smooth_label_derivative (u := A X) (Density.smooth_label_derivative h.2.2.1)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    (hh.continuousOn.mono (prod_mono hs (subset_univ _)))
  refine ⟨max B 0,fun s ht' p q => ?_⟩
  have hp : Periodic3 (A X s) := (h.2.1 s (hs ht')).1.periodic_deriv
  have hc : ContDiff ℝ ∞ (A X s) := (slice_smooth h.2.2.1 (hs ht')).fderiv_right (by simp)
  have hd (z : E) : ‖fderiv ℝ (A X s) z‖ ≤ max B 0 := by
    rw [hp.derivative z (rep (proj z)) (proj_rep _).symm]
    exact (hB (s,rep (proj z)) ⟨ht',rep_mem _⟩).trans (le_max_left _ _)
  exact (periodic_lip hp (hc.differentiable (by simp)) hd p q).trans
    (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (td_nonneg _ _) (td_le_one _ _) hα)
      (le_max_right _ _))

def accelDeriv (K : Field) (X : Sheet) (s : ℝ) := fderiv ℝ (F K (X.x s))

lemma SmoothSheet.deriv_A (h : SmoothSheet K φ X (Ico 0 T)) (ht : t ∈ Ioo 0 T)
    (p v : E) : HasDerivAt (fun s => A X s p v) (DV X t p v) t :=
  label_time_derivative h.2.2.1 ht (g := X.v t) (fun q =>
    ((h.2.1 t ⟨ht.1.le,ht.2⟩).2.2 q).hasDerivAt (Ico_mem_nhds ht.1 ht.2)) p v

lemma SmoothSheet.deriv_DV (h : SmoothSheet K φ X (Ico 0 T)) (ht : t ∈ Ioo 0 T)
    (p v : E) : HasDerivAt (fun s => DV X s p v) (accelDeriv K X t p v) t :=
  label_time_derivative h.2.2.2.1 ht (g := F K (X.x t)) (fun q =>
    (h.2.2.2.2 t ⟨ht.1.le,ht.2⟩ q).2.hasDerivAt (Ico_mem_nhds ht.1 ht.2)) p v

lemma SmoothSheet.accel_integrable (h : SmoothSheet K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T)
    (p v : E) :
    IntegrableOn (fun s => (t-s) • accelDeriv K X s p v) (Ico 0 t) := by
  have hc : ContinuousOn (fun s => accelDeriv K X s p) (Ico 0 T) :=
    cont_time (g := accelDeriv K X) h.continuous_DF p
  have hi : ContinuousOn (fun s => (t-s) • accelDeriv K X s p v) (Icc 0 t) :=
    ((continuousOn_const.sub continuousOn_id).smul (hc.clm_apply continuousOn_const)).mono
      (Icc_subset_Ico_right ht.2)
  exact hi.integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem SmoothSheet.deformation (h : SmoothSheet K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T)
    (p v : E) : A X t p v = v + t • DV X 0 p v +
      ∫ s in Ico 0 t, (t-s) • accelDeriv K X s p v := by
  let g := fun s => A X s p v + (t-s) • DV X s p v
  have hc : ContinuousOn g (Icc 0 t) := by
    have ha := (cont_time h.continuous_A p).clm_apply (continuousOn_const (c := v))
    have hv := (cont_time h.continuous_DV p).clm_apply (continuousOn_const (c := v))
    exact (ha.add ((continuousOn_const.sub continuousOn_id).smul hv)).mono
      (Icc_subset_Ico_right ht.2)
  have hd (s) (hs : s ∈ Ioo 0 t) : HasDerivAt g ((t-s) • accelDeriv K X s p v) s := by
    have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    refine ((h.deriv_A hs' p v).add
      (((hasDerivAt_id' s).const_sub t).smul (h.deriv_DV hs' p v))).congr_deriv ?_
    simp only [neg_smul,one_smul]
    abel
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc hd
    ((intervalIntegrable_iff_integrableOn_Ico_of_le ht.1).mpr (h.accel_integrable ht p v))
  have h0 : A X 0 p v = v := by rw [A,h.1.1,fderiv_id]; rfl
  rw [intervalIntegral.integral_of_le ht.1,← integral_Ico_eq_integral_Ioc] at he
  simp only [g,sub_self,zero_smul,add_zero,sub_zero,h0] at he
  rw [he]
  abel

theorem SmoothSheet.deformation_sub (h : SmoothSheet K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T)
    (p q v : E) : (A X t p - A X t q) v = t • (DV X 0 p - DV X 0 q) v +
      ∫ s in Ico 0 t, (t-s) • (accelDeriv K X s p - accelDeriv K X s q) v := by
  simp only [sub_apply, h.deformation ht,smul_sub]
  rw [integral_sub (h.accel_integrable ht p v) (h.accel_integrable ht q v)]
  abel

end ColdSheet.Three
