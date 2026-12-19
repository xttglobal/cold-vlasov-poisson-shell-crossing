/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Soft.Observer
import ColdSheet.Three.Kernel.Bounds
import ColdSheet.Three.Kernel.Calculus

/-! Global existence of the softened sheet, jointly smooth in time and labels. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
namespace ColdSheet.Three.Soft

variable {u : E → ℝ → Motion} {T : ℝ} {k v : C(E,E)}

def sheet (u : E → ℝ → Motion) : Sheet :=
  ⟨fun t q => (u q t).1.2, fun t q => (u q t).2.2⟩

theorem motion_derivatives (hu : ∀ q, Solves (rhs k) T (u q)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (q : E) :
    HasDerivWithinAt (fun s => (sheet u).x s q) ((sheet u).v t q) (Icc 0 T) t ∧
    HasDerivWithinAt (fun s => (sheet u).v s q) (observe k (u q t).1) (Icc 0 T) t := by
  let eval := ContinuousLinearMap.snd ℝ Source E
  exact ⟨(eval.comp (ContinuousLinearMap.fst ℝ State State)).hasFDerivAt.comp_hasDerivWithinAt
      t (hu q t ht),
    (eval.comp (ContinuousLinearMap.snd ℝ State State)).hasFDerivAt.comp_hasDerivWithinAt
      t (hu q t ht)⟩

theorem sheet_kinematic (hk : ContDiff ℝ ∞ k) (hp : Periodic3 k) (hv : Periodic3 v)
    (h0 : ∀ q, u q 0 = initial v q) (hu : ∀ q, Solves (rhs k) T (u q)) :
    Kinematic (sheet u) (Icc 0 T) := by
  intro t ht
  refine ⟨?_,?_,fun q => (motion_derivatives hu ht q).1⟩
  · intro q r he
    have h := shift_eq hk hp hv h0 hu he ht
    change (u q t).1.2 - q = (u r t).1.2 - r
    rw [← h]
    change (u q t).1.2 - q = (u q t).1.2 + (r-q) - r
    abel
  · intro q r he
    have h := shift_eq hk hp hv h0 hu he ht
    change (u q t).2.2 = (u r t).2.2
    rw [← h]
    exact (add_zero _).symm

theorem sheet_force (hk : ContDiff ℝ ∞ k) (h0 : ∀ q, u q 0 = initial v q)
    (hu : ∀ q, Solves (rhs k) T (u q)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hc : Continuous ((sheet u).x t)) (q : E) :
    Absolute k ((sheet u).x t) q ∧ F k ((sheet u).x t) q = observe k (u q t).1 := by
  have h : Continuous (fun p => k ((sheet u).x t q - (sheet u).x t p)) :=
    hk.continuous.comp (continuous_const.sub hc)
  refine ⟨integrable_dq_cont h, ?_⟩
  rw [F, dq, integral_map measurable_rep.aemeasurable h.aestronglyMeasurable, observe_apply]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change k ((u q t).1.2 - (u (rep p) t).1.2) = k ((u q t).1.2 - (u q t).1.1 (representative p))
  rw [source_eq hk h0 hu q (representative p) ht]
  rfl

theorem sheet_solution {φ : Potential} (hk : ContDiff ℝ ∞ k) (hp : Periodic3 k)
    (hv : Periodic3 v) (hs : ContDiff ℝ ∞ v) (he : (v : Field) = u₀ φ)
    (h0 : ∀ q, u q 0 = initial v q) (hu : ∀ q, Solves (rhs k) T (u q)) :
    SmoothSheet k φ (sheet u) (Icc 0 T) := by
  have hi : ContDiff ℝ ∞ (fun q => u q 0) := by
    rw [show (fun q => u q 0) = initial v from funext h0]
    exact initial_smooth hs
  have hj := joint_smooth (rhs_smooth hk) hu hi
  refine ⟨?_,sheet_kinematic hk hp hv h0 hu,hj.fst.snd,hj.snd.snd,?_⟩
  · constructor
    · funext q
      change (u q 0).1.2 = q
      rw [h0]
      rfl
    · rw [← he]
      funext q
      change (u q 0).2.2 = v q
      rw [h0]
      rfl
  · intro t ht q
    have hc : Continuous ((sheet u).x t) :=
      continuous_iff_continuousAt.mpr fun p =>
        (smooth_labels (rhs_smooth hk) hu hi ht p).fst.snd.continuousAt
    obtain ⟨ha,hf⟩ := sheet_force hk h0 hu ht hc q
    refine ⟨ha,?_⟩
    rw [hf]
    exact (motion_derivatives hu ht q).2

end ColdSheet.Three.Soft

namespace ColdSheet.Three
open Soft

theorem soft_exists {Γ K χ φ T ε} (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hφ : SmoothMeanZero φ) (hT : 0 ≤ T) (hε : ε ∈ Ioc (0:ℝ) 1) :
    ∃ Y, SoftSheet K χ ε φ Y T := by
  have hK := softBounds hg hχ
  have hs := hK.1 ε hε.1
  have hp : Periodic3 (softened K χ ε) := by
    rw [Kernel.avg_pos hε.1]
    exact Kernel.periodic_avg hg.2.1 χ ε
  have hv : ContDiff ℝ ∞ (u₀ φ) := Kernel.gradient_smooth hφ.2.1
  obtain ⟨B,hB,hb⟩ := Sheet.soft_bdd hK hε
  obtain ⟨L,hl⟩ := Sheet.soft_lip hK hε
  let k : C(E,E) := ⟨softened K χ ε,hs.continuous⟩
  let v : C(E,E) := ⟨u₀ φ,hv.continuous⟩
  obtain ⟨u,h0,hu⟩ := family_exists (k := k) hl hB hb v hT
  exact ⟨sheet u, sheet_solution hs hp (Kernel.gradient_periodic hφ.1) hv rfl h0 hu⟩

end ColdSheet.Three
