/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.ConsistencyUniform
import ColdSheet.Three.Before.Quadrature
import ColdSheet.Three.Before.Tidal
import ColdSheet.Three.Geometry.Resolve
import ColdSheet.Three.Geometry.Det
import ColdSheet.Three.Density.ForceBound

/-! # The dual moving frame used by the wave equation -/
noncomputable section
open Set Filter ColdSheet.Three.Geometry
open scoped Topology Matrix ContDiff RealInnerProductSpace
namespace ColdSheet.Three.Approx
variable {Γ φ : Potential} {K : Field} {X : Sheet} {t T : ℝ}

def waveNormal (X : Sheet) (i : Fin 3) (t : ℝ) (q : E) :=
  dualOp (Ring.inverse (A X t q)) (axes i)

def normalLabel (X : Sheet) (i : Fin 3) (t : ℝ) (q : E) :=
  Ring.inverse (A X t q) (waveNormal X i t q)

def coord (i : Fin 3) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

lemma smooth_jacobian (hx : SmoothSheet K φ X (Ico 0 T)) :
    ContDiffOn ℝ ∞ (Function.uncurry (J X)) (Ico 0 T ×ˢ univ) :=
  Geometry.jac_smooth.comp_contDiffOn (Sheet.smooth_A hx)

lemma waveNormal_zero (hx : Initial φ X) (i : Fin 3) (q : E) :
    waveNormal X i 0 q = axes i := by
  have ha : A X 0 q = 1 := by rw [A,hx.1,fderiv_id]; rfl
  rw [waveNormal,ha,Ring.inverse_one]
  change ContinuousLinearMap.adjoint (1 : Mat) (axes i) = _
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

lemma normal_pair (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (i : Fin 3) (q v : E) :
    ⟪waveNormal X i t q,A X t q v⟫ = v i := by
  change ⟪ContinuousLinearMap.adjoint (Ring.inverse (A X t q)) (axes i),_⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.mul_apply,
    Ring.inverse_mul_cancel _ (hx.A_unit ht q),ContinuousLinearMap.one_apply,real_inner_comm]
  exact EuclideanSpace.inner_basisFun_real (Fin 3) v i

lemma normal_push (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (i : Fin 3) (q : E) :
    A X t q (normalLabel X i t q) = waveNormal X i t q :=
  congrArg (fun M : Mat => M (waveNormal X i t q)) (Ring.mul_inverse_cancel _ (hx.A_unit ht q))

lemma normal_sq (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (i : Fin 3) (q : E) :
    normalLabel X i t q i = ‖waveNormal X i t q‖^2 := by
  rw [← normal_pair hx ht,normal_push hx ht,real_inner_self_eq_norm_sq]

lemma normal_pos (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (i : Fin 3) (q : E) :
    0 < ‖waveNormal X i t q‖^2 := by
  refine sq_pos_of_pos (norm_pos_iff.mpr fun hn => ?_)
  have hv := normal_pair hx ht i q (axes i)
  rw [hn,inner_zero_left,← EuclideanSpace.inner_basisFun_real] at hv
  exact zero_ne_one (hv.trans (axes.inner_eq_one i))

lemma normal_smooth (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (Function.uncurry (waveNormal X i)) (Ico 0 T ×ˢ univ) :=
  ((dualOp (G := E) (H := E)).contDiff.comp_contDiffOn
    (Early.invA_smooth hx)).clm_apply contDiffOn_const

lemma normalLabel_smooth (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (Function.uncurry (normalLabel X i)) (Ico 0 T ×ˢ univ) :=
  (Early.invA_smooth hx).clm_apply (normal_smooth hx i)

lemma normal_periodic (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (i : Fin 3) :
    Periodic3 (waveNormal X i t) := by
  intro p q h
  have ha : A X t p = A X t q := lift_deriv (hx.1.2.1 t ht).1 _ _ h
  rw [waveNormal,waveNormal,ha]

lemma coords_dual (L : Mat) : coords (dualOp L) = (coords L)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply,coords_apply,coords_apply,← EuclideanSpace.inner_basisFun_real,
    ← EuclideanSpace.inner_basisFun_real]
  change ⟪ContinuousLinearMap.adjoint L (axes j),axes i⟫ = ⟪L (axes i),axes j⟫
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm]

lemma lagrange_pair (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 T))
    (ht : t ∈ Ico 0 T) (q v w : E) : ⟪DV X t q v,A X t q w⟫ = ⟪A X t q v,DV X t q w⟫ := by
  obtain ⟨H,hH⟩ := hx.labelFlow hφ.1.2.1 (tidalIdentity hg) q
  have hm : (dualOp (A X t q)).comp (DV X t q) = (dualOp (DV X t q)).comp (A X t q) := by
    have he := hH.lagrange ht
    have he' : coords ((dualOp (A X t q)).comp (DV X t q)) =
        coords ((dualOp (DV X t q)).comp (A X t q)) := by
      rw [coords_comp,coords_comp,coords_dual,coords_dual]; exact he
    exact ContinuousLinearMap.coe_injective (LinearMap.toMatrix axes.toBasis
      axes.toBasis |>.injective he')
  have he := congrArg (fun L : Mat => ⟪L v,w⟫) hm
  change ⟪ContinuousLinearMap.adjoint (A X t q) (DV X t q v),w⟫ =
    ⟪ContinuousLinearMap.adjoint (DV X t q) (A X t q v),w⟫ at he
  rwa [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left] at he

lemma smooth_time {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → E → G} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    (ht : t ∈ Ioo 0 T) (q : E) : DifferentiableAt ℝ (fun s => f s q) t := by
  have hc : ContDiffOn ℝ ∞ (fun s => f s q) (Ico 0 T) :=
    hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => ⟨hs,mem_univ _⟩
  exact (hc.differentiableOn (by simp)).differentiableAt (Ico_mem_nhds ht.1 ht.2)

lemma normal_deriv (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 T))
    (ht : t ∈ Ioo 0 T) (i : Fin 3) (q : E) :
    HasDerivAt (fun s => waveNormal X i s q) (-(DV X t q (normalLabel X i t q))) t := by
  have hd := (smooth_time (normal_smooth hx i) ht q).hasDerivAt
  refine hd.congr_deriv ?_
  apply ext_inner_right ℝ
  intro y
  obtain ⟨v,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp (hx.A_unit
    (Ioo_subset_Ico_self ht) q)).2 y
  have h₁ := hd.inner ℝ (hx.1.deriv_A ht q v)
  have h₂ := (hasDerivAt_const t (v i)).congr_of_eventuallyEq
    (show (fun s => ⟪waveNormal X i s q,A X s q v⟫) =ᶠ[𝓝 t] fun _ => v i by
      filter_upwards [Ico_mem_nhds ht.1 ht.2] with s hs using normal_pair hx hs i q v)
  rw [inner_neg_left,lagrange_pair hg hφ hx (Ioo_subset_Ico_self ht),
    normal_push hx (Ioo_subset_Ico_self ht)]
  exact eq_neg_of_add_eq_zero_right (h₁.unique h₂)

end ColdSheet.Three.Approx
