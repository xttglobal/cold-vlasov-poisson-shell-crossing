/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Uniform

/-! Carry the Eulerian force parameter as a constant state coordinate,
so its translations obey the same autonomous differential equation. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ColdSheet.Three.Local

variable {α r T : ℝ} {A : Jet α → Jet α} {P : Jet α → End α}
variable {u : ℝ → State α} {v w : Jet α}

theorem frozen_smooth (ha : α ∈ Ioo (0:ℝ) 1)
    (hA : ContDiffOn ℝ ∞ A (ball 0 r)) (hP : ContDiffOn ℝ ∞ P (ball 0 r))
    (he : ∀ x ∈ ball (0:Jet α) r, ∀ w a,
      translate a (affine A P w x) = affine A P (translate a w) (translate a x))
    (hu : Soft.Solves (rhs (affine A P w)) T u) (h0 : u 0 = (0,v))
    (hm : ∀ t ∈ Icc 0 T, (u t).1 ∈ ball (0:Jet α) r)
    (hv : ContDiff ℝ ∞ (val v)) (hw : ContDiff ℝ ∞ (val w)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => translate p.2 (u p.1).1) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × E => translate p.2 (u p.1).2) (Icc 0 T ×ˢ univ) := by
  let S : Set (State α × Jet α) := {z | z.1.1 ∈ ball 0 r}
  let f := fun z : State α × Jet α => (rhs (affine A P z.2) z.1,(0:Jet α))
  let U := fun a t => (shift a (u t),translate a w)
  have ho : IsOpen S := isOpen_ball.preimage continuous_fst.fst
  have hf : ContDiffOn ℝ ∞ f S := by
    have hx : MapsTo (fun z : State α × Jet α => z.1.1) S (ball 0 r) := fun _ h => h
    exact (contDiffOn_fst.snd.prodMk ((hA.comp contDiffOn_fst.fst hx).add
      ((hP.comp contDiffOn_fst.fst hx).clm_apply contDiffOn_snd))).prodMk contDiffOn_const
  have hsol (a) : Soft.Solves f T (U a) := by
    intro t ht
    have hd := (shift a).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
    have hs : shift a (rhs (affine A P w) (u t)) = rhs (affine A P (translate a w)) (shift a (u t)) :=
      Prod.ext rfl (he _ (hm t ht) w a)
    rw [hs] at hd
    exact hd.prodMk (hasDerivWithinAt_const _ _ _)
  have hmem (a) : MapsTo (U a) (Icc 0 T) S := by
    intro t ht
    change translate a (u t).1 ∈ ball 0 r
    rw [mem_ball_zero_iff,translate_norm]
    exact mem_ball_zero_iff.mp (hm _ ht)
  have hs : ContDiff ℝ ∞ (fun a => U a 0) := by
    change ContDiff ℝ ∞ (fun a => ((translate a (u 0).1,translate a (u 0).2),translate a w))
    simp only [h0,map_zero]
    exact (contDiff_const.prodMk (smooth_orbit ha hv)).prodMk (smooth_orbit ha hw)
  have hj := joint_smooth_on ho hf hsol hmem hs
  exact ⟨hj.fst.fst,hj.fst.snd⟩

end ColdSheet.Three.Local
