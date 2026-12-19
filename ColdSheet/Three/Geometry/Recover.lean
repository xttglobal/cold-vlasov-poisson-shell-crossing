/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Axis
import ColdSheet.Three.Geometry.Resolve
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Recover a symmetric matrix from its action on a two-plane and its trace -/
noncomputable section
open InnerProductSpace NormedSpace
open scoped InnerProductSpace
namespace ColdSheet.Three.Geometry

def tr : Mat →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

abbrev DataSpace := Mat × Mat × ℝ

def samples (A : Mat) : Mat →L[ℝ] DataSpace :=
  ((ContinuousLinearMap.compL ℝ E E E).flip A).prod
    (((ContinuousLinearMap.id ℝ Mat) - dualOp).prod tr)

lemma samples_smooth : ContDiff ℝ 1 samples := by
  refine contDiff_clm_apply_iff.mpr (fun D => ?_)
  change ContDiff ℝ 1 (fun L : Mat => (D.comp L,D-dualOp D,tr D))
  exact (contDiff_const.clm_comp contDiff_id).prodMk contDiff_const

lemma normal_test {L V : Mat} {v w : E} (hv : ‖v‖ = 1) (hLv : L v = 0)
    (hV : fderiv ℝ jac L V ≠ 0) (hw : ∀ x, ⟪w,L x⟫_ℝ = 0) (hz : ⟪w,V v⟫_ℝ = 0) :
    w = 0 := by
  by_contra hne
  have hn (x) : ⟪NormedSpace.normalize w,L x⟫_ℝ = 0 := by
    rw [NormedSpace.normalize,real_inner_smul_left,hw,mul_zero]
  apply hV
  rw [jac_normal_component _ _ hv (norm_normalize hne) hLv hn,
    NormedSpace.normalize,real_inner_smul_left,hz,mul_zero,zero_mul]

lemma normal_range {L V D : Mat} {v : E} (hv : ‖v‖ = 1) (hLv : L v = 0)
    (hV : fderiv ℝ jac L V ≠ 0) (hs : D = dualOp D) (hD : D.comp L = 0)
    (ht : tr D = 0) : D = 0 := by
  have hinner (x y : E) : ⟪D x,y⟫_ℝ = ⟪x,D y⟫_ℝ := by
    calc
      _ = ⟪dualOp D x,y⟫_ℝ := congrArg (fun T : Mat => ⟪T x,y⟫_ℝ) hs
      _ = _ := ContinuousLinearMap.adjoint_inner_left _ _ _
  have hn (p x : E) : ⟪D p,L x⟫_ℝ = 0 := by
    rw [hinner,← ContinuousLinearMap.comp_apply,hD]
    simp
  obtain ⟨n,hn1,hN⟩ := unit_normal (L := L) (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨v,hLv,norm_ne_zero_iff.mp (by rw [hv];exact one_ne_zero)⟩))
  have hnv : ⟪n,V v⟫_ℝ ≠ 0 := by
    intro he
    have hh := normal_test hv hLv hV hN he
    rw [hh,norm_zero] at hn1
    exact zero_ne_one hn1
  have hspan (p) : D p = (⟪D p,V v⟫_ℝ / ⟪n,V v⟫_ℝ) • n := by
    apply sub_eq_zero.mp
    apply normal_test hv hLv hV
    · intro y
      rw [inner_sub_left,hn,real_inner_smul_left,hN,mul_zero,sub_zero]
    · rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ hnv,sub_self]
  have hproj (p) : ⟪n,D p⟫_ℝ • n = D p := by
    conv_lhs => rw [hspan p, real_inner_smul_right, real_inner_self_eq_norm_sq,hn1,one_pow,mul_one]
    exact (hspan p).symm
  have he : D = rankOne ℝ n (D n) := by
    ext p
    rw [rankOne_apply,hinner,hproj]
  have ht' : ⟪D n,n⟫_ℝ = 0 := by
    rw [he] at ht
    exact (trace_rankOne (𝕜 := ℝ) n (D n)).symm.trans ht
  have hDn : D n = 0 := (hproj n).symm.trans (by rw [← hinner,ht',zero_smul])
  rw [he,hDn,map_zero]

lemma samples_injective {L : Mat} (h : jac L = 0 → fderiv ℝ jac L ≠ 0) :
    Function.Injective (samples L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hd
  change (D.comp L,D-dualOp D,tr D) = ((0 : Mat), (0 : Mat), (0:ℝ)) at hd
  obtain ⟨hD,hs,ht⟩ : D.comp L = 0 ∧ D = dualOp D ∧ tr D = 0 := by
    simpa only [Prod.mk.injEq,sub_eq_zero] using hd
  by_cases hj : jac L = 0
  · obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp
      (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hj)
    obtain ⟨V,hV⟩ := DFunLike.ne_iff.mp (h hj)
    have hv' : L v = 0 := hv
    exact normal_range (norm_normalize hne)
      (by rw [NormedSpace.normalize,map_smul,hv',smul_zero]) hV hs hD ht
  · let e := jacEquiv L hj
    apply ContinuousLinearMap.ext
    intro p
    have hh : D (e (e.symm p)) = 0 := congrArg (fun T : Mat => T (e.symm p)) hD
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hh

end ColdSheet.Three.Geometry
