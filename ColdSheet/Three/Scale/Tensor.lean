/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Projection
import ColdSheet.Three.Before.RankRecover
import ColdSheet.Three.Geometry.SoftTensor

noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry

variable {C M l : ℝ} {n k j : ℕ} {q u v : E} {Y : Field}

lemma D_self (h : Model Y l M n) (k : ℕ) (q : E) : D k Y q = dualOp (D k Y q) := by
  unfold D
  rw [← dualOp.integral_comp_comm (D_int h k q)]
  exact integral_congr_ae (Eventually.of_forall fun u => dual_of_coords (shell_sym k _))

lemma D_trace (h : Model Y l M n) (k : ℕ) (q : E) :
    tr (D k Y q) = B (k+1) Y q - B k Y q := by
  have hi (i : ℕ) : Integrable (fun u => charge i (Y q - Y u)) dq :=
    integrable_dq_cont ((charge_smooth i).continuous.comp (continuous_const.sub h.smooth.continuous))
  unfold D B
  rw [← tr.integral_comp_comm (D_int h k q),← integral_sub (hi _) (hi _)]
  exact integral_congr_ae (Eventually.of_forall fun u => (trace_coords _).trans (shell_trace k _))

lemma tensor_rank {L T : Mat} (hr : 0 < σ₂ L) (hs : T = dualOp T) :
    T = tangent L (T.comp L) + tr T • contact L := by
  have he : samples L T = (T.comp L,0,0) + tr T • ((0,0,1) : DataSpace) := by
    change (T.comp L,T-dualOp T,tr T) = _
    have hz : tr T • (0 : Mat) = 0 := by ext x; simp
    simp only [sub_eq_zero.mpr hs,Prod.mk_add_mk,Prod.smul_mk,hz,smul_eq_mul,mul_one,
      add_zero,zero_add]
  have h : recover L (samples L T) = T := resolve_apply (BeforeTime.samples_rank hr) T
  rw [he,map_add,map_smul] at h
  exact h.symm

lemma D_split (h : Model Y l M n) (k : ℕ) (q : E) (L : Mat) (hr : 0 < σ₂ L) :
    D k Y q - (B (k+1) Y q - B k Y q) • contact L =
      tangent L ((D k Y q).comp L) := by
  apply sub_eq_iff_eq_add.mpr
  rw [← D_trace h k q]
  exact tensor_rank hr (D_self h k q)

variable {R : ℝ} {L N : Mat}

lemma contact_le (hr : ‖recover L‖ ≤ R) : ‖contact L‖ ≤ R := by
  have he : ‖((0,0,1) : DataSpace)‖ = 1 := by simp [Prod.norm_def]
  exact ((recover L).le_of_opNorm_le hr (0,0,1)).trans_eq (by rw [he,mul_one])

lemma contact_sub (hr : ‖recover L - recover N‖ ≤ R) : ‖contact L - contact N‖ ≤ R := by
  have he : ‖((0,0,1) : DataSpace)‖ = 1 := by simp [Prod.norm_def]
  exact ((recover L - recover N).le_of_opNorm_le hr (0,0,1)).trans_eq (by rw [he,mul_one])

lemma tangent_le (hr : ‖recover L‖ ≤ R) (T : Mat) : ‖tangent L T‖ ≤ R * ‖T‖ := by
  have he : ‖((T,0,0) : DataSpace)‖ = ‖T‖ := by simp [Prod.norm_def]
  exact ((recover L).le_of_opNorm_le hr (T,0,0)).trans_eq (by rw [he])

end ColdSheet.Three.Scale
