/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Rank
import ColdSheet.Three.Track.Residual

noncomputable section
open Set Real
open scoped RealInnerProductSpace Matrix ContDiff
namespace ColdSheet.Three.Density.Track

lemma tilt_trace {d r b N : ℝ} (hd : 0 < d) (hn : 0 < N) (hr : 0 < 1 + r*b) :
    d*(1+r*b) * (-(1/d-1) + (r*(b/(d*N))/(1+r*b))*N) = d*(1+r*b)-1 := by
  field_simp
  ring

lemma tilt_zero {Γ : Potential} {K Y : Field} (hg : IsGreen Γ K)
    (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hp : ∀ q, 0 < jac Y q)
    (q w m : E) (i : Fin 3) (hm : ∀ v : E, ⟪m,fderiv ℝ Y q v⟫ = v i)
    (r : ℝ) (hr : 0 < 1 + r*w i) :
    ∀ a b, residual (perturb i r (fderiv ℝ Y q) (fderiv ℝ Y q w))
      (perturb i r (fderiv ℝ (F K Y) q)
        (fderiv ℝ (F K Y) q w + (w i / (jac Y q * ‖m‖^2)) • m)) a b = 0 := by
  obtain ⟨H,hs,ht,he⟩ := tidalIdentity hg Y hy hc hp q
  have hn : 0 < ‖m‖^2 := by
    have hn' : m ≠ 0 := by
      intro h
      have h' := hm (axes i)
      simp [h,axes] at h'
    exact pow_pos (norm_pos_iff.mpr hn') _
  let b := w i / (jac Y q * ‖m‖^2)
  let c := r*b/(1+r*w i)
  have htilt := tilt_matrix (i := i) (he.trans (Matrix.neg_mul H _).symm)
    w m hm r b c (div_mul_cancel₀ _ hr.ne')
  apply residual_zero htilt
  · rw [Matrix.transpose_add,Matrix.transpose_neg,hs,Matrix.transpose_smul,normal_symm]
  rw [perturb_det,Matrix.trace_add,Matrix.trace_neg,ht,Matrix.trace_smul,normal_trace,smul_eq_mul]
  exact tilt_trace (hp q) hn hr

lemma gap_le {r b : ℝ} (hr : |r| ≤ 1) : 1 - |b| ≤ 1 + r*b := by
  have h : -(r*b) ≤ |b| := (neg_le_abs (r*b)).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg b) hr)
  linarith

end ColdSheet.Three.Density.Track
