/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Potential
import ColdSheet.Three.Before.Time
import ColdSheet.Rank2.Label

/-! # The matrix equations along a classical label

The only spatial identity used is the derivative of the force on one
smooth diffeomorphic lift, with its symmetry and trace. -/
noncomputable section
open Set Filter ColdSheet.Rank2
open scoped ContDiff Topology Matrix
namespace ColdSheet.Three

/-- The force derivative has Eulerian Jacobian -H. -/
def TidalIdentity (K : Field) : Prop :=
  ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
    (∀ q, 0 < (fderiv ℝ Y q).toLinearMap.det) →
    ∀ q, ∃ H : M3, Hᵀ = H ∧ H.trace = 1 / (fderiv ℝ Y q).toLinearMap.det - 1 ∧
      coords (fderiv ℝ (F K Y) q) = -(H * coords (fderiv ℝ Y q))

def aPath (X : Sheet) (q : E) (t : ℝ) : M3 := coords (A X t q)
def vPath (X : Sheet) (q : E) (t : ℝ) : M3 := coords (DV X t q)

lemma aPath_det (X : Sheet) (q : E) (t : ℝ) : (aPath X q t).det = J X t q :=
  coords_det _

private lemma coord_cont {T : ℝ} {B : ℝ → E → Mat}
    (hc : ContinuousOn (Function.uncurry B) (Ico 0 T ×ˢ univ)) (q : E) :
    MCont (fun t => coords (B t q)) (Ico 0 T) := by
  intro i j
  simp_rw [coords_apply]
  have hc' : ContinuousOn (fun t => B t q) (Ico 0 T) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, mem_univ q⟩)
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn
    (hc'.clm_apply continuousOn_const)

private lemma coord_has {T : ℝ} {f : ℝ → Field}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) {g : Field}
    (hd : ∀ p, HasDerivAt (fun s => f s p) (g p) t) (q : E) :
    MHas (fun s => coords (fderiv ℝ (f s) q)) (coords (fderiv ℝ g q)) t := by
  intro i j
  simp_rw [coords_apply]
  let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  exact p.hasFDerivAt.comp_hasDerivAt t (label_time_derivative hf ht hd q (axes j))

variable {K : Field} {φ : Potential} {T : ℝ} {X : Sheet}

lemma initial_vPath (hi : Initial φ X) (q : E) :
    vPath X q 0 = coords (fderiv ℝ (u₀ φ) q) := by
  rw [vPath, DV, hi.2]

/-- Along any label of a classical solution the exact ODE hypotheses of
the moving-area argument follow from the spatial Poisson identity. -/
theorem Classical.labelFlow (hX : Classical K φ X (Ico 0 T))
    (hc : ContDiff ℝ ∞ φ) (hK : TidalIdentity K) (q : E) :
    ∃ H, LabelFlow (aPath X q) (vPath X q) H T := by
  classical
  obtain ⟨hs, hJ⟩ := hX
  have hh (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    hK _ (hs.2.1 t ⟨ht.1.le,ht.2⟩).1 (slice_smooth hs.2.2.1 ⟨ht.1.le,ht.2⟩)
      (hJ t ⟨ht.1.le,ht.2⟩) q
  let H := fun t => if h : t ∈ Ioo 0 T then (hh t h).choose else (0 : M3)
  have hH (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (H t)ᵀ = H t ∧ (H t).trace = 1 / (aPath X q t).det - 1 ∧
        coords (fderiv ℝ (F K (X.x t)) q) = - (H t * aPath X q t) := by
    rw [aPath_det, show H t = (hh t ht).choose by exact dif_pos ht]
    exact (hh t ht).choose_spec
  refine ⟨H, coord_cont hs.continuous_A q, coord_cont hs.continuous_DV q, ?_, ?_,
    ?_, ?_, fun t ht => (hH t ht).1, fun t ht => (hH t ht).2.1, ?_⟩
  · intro t ht
    exact coord_has hs.2.2.1 ht (g := X.v t) (fun p =>
      ((hs.2.1 t ⟨ht.1.le,ht.2⟩).2.2 p).hasDerivAt (Ico_mem_nhds ht.1 ht.2)) q
  · intro t ht
    rw [← (hH t ht).2.2]
    exact coord_has hs.2.2.2.1 ht (g := F K (X.x t)) (fun p =>
      ((hs.2.2.2.2 t ⟨ht.1.le,ht.2⟩ p).2).hasDerivAt (Ico_mem_nhds ht.1 ht.2)) q
  · rw [aPath, A, hs.1.1, fderiv_id]
    exact LinearMap.toMatrix_id _
  · rw [initial_vPath hs.1]
    exact hess_symmetric hc _
  · intro t ht
    rw [aPath_det]
    exact hJ t ht q

end ColdSheet.Three
