/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import ColdSheet.Three.Torus
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # First variations as the crossing is approached

Use the ordinary one-sided derivative at a fixed label, then vary the
label by a vector times the time increment. The mixed remainder is
controlled by the uniform convergence of the deformation gradient.
-/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

lemma smooth_slice (hc : Classical K φ X (Ico 0 τ)) {t : ℝ} (ht : t ∈ Ico 0 τ) :
    ContDiff ℝ 1 (X.x t) := by
  have hs : ContDiff ℝ ∞ (fun q : E => (t,q)) := contDiff_const.prodMk contDiff_id
  exact (hc.1.2.2.1.comp_contDiff hs (fun q => ⟨ht, mem_univ q⟩)).of_le (by simp)

lemma uniform_A (hi : Inputs X τ) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[<] τ, ∀ q, ‖A X t q - A X τ q‖ ≤ δ := by
  intro δ hδ
  exact ((hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).1 δ hδ).mono fun _ h => h.1

lemma endpoint_bound (hτ : 0 < τ) (hi : Inputs X τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[<] τ, ∀ q, ‖A X t q‖ ≤ M := by
  obtain ⟨B,hB,h⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  refine ⟨1 + B + ‖A X τ 0‖, add_nonneg (add_nonneg zero_le_one hB.le) (norm_nonneg _), ?_⟩
  filter_upwards [uniform_A hi 1 one_pos] with t ht q
  have h1 := (h τ ⟨hτ.le,le_rfl⟩).1 q 0
  have h2 : td q 0 ^ ((1:ℝ)/2) ≤ 1 :=
    Real.rpow_le_one (td_nonneg q 0) (td_le_one q 0) (by norm_num)
  have h3 := h1.trans (mul_le_of_le_one_right hB.le h2)
  linarith only [ht q, h3, norm_sub_norm_le (A X t q) (A X τ q),
    norm_sub_norm_le (A X τ q) (A X τ 0)]

lemma endpoint_velocity (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (q : E) : HasDerivWithinAt (fun t => X.x t q) (X.v τ q) (Iio τ) τ := by
  have h' (t) (ht : t ∈ Ioo 0 τ) : HasDerivAt (fun s => X.x s q) (X.v t q) t :=
    ((hc.1.2.1 t (Ioo_subset_Ico_self ht)).2.2 q).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  have he : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo 0 τ := Ioo_mem_nhdsLT hτ
  have hlim : Tendsto (fun t => deriv (fun s => X.x s q) t) (𝓝[<] τ) (𝓝 (X.v τ q)) :=
    (hi.2.1 q).2.congr' (he.mono fun t ht => (h' t ht).deriv.symm)
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv
    (s := Ioo 0 τ) (f := fun s => X.x s q)
    (fun t ht => (h' t ht).differentiableAt.differentiableWithinAt)
    ((hi.2.1 q).1.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)) he hlim).mono
    Iio_subset_Iic_self

def shift (τ : ℝ) (q v : E) (t : ℝ) := q + (t-τ) • v

@[simp] lemma shift_self (q v : E) : shift τ q v τ = q := by simp [shift]

lemma shift_deriv (q v : E) : HasDerivAt (shift τ q v) v τ := by
  simpa only [one_smul] using! (((hasDerivAt_id' τ).sub_const τ).smul_const v).const_add q

lemma mixed_remainder (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (q v : E) :
    Tendsto (fun t => (t-τ)⁻¹ • ((X.x t - X.x τ) (shift τ q v t) - (X.x t - X.x τ) q))
      (𝓝[<] τ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (‖v‖ + 1)
  have hd : 0 < δ := div_pos hε (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
  have hsmall : δ * ‖v‖ < ε := by
    have he : δ * (‖v‖ + 1) = ε := div_mul_cancel₀ _
      (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos).ne'
    linarith only [hd, he]
  filter_upwards [uniform_A hi δ hd, Ioo_mem_nhdsLT hτ] with t ht hmem
  have hdiff := (smooth_slice hc (Ioo_subset_Ico_self hmem)).differentiable one_ne_zero
  have hD (x : E) : HasFDerivAt (X.x t - X.x τ) (A X t x - A X τ x) x :=
    (hdiff x).hasFDerivAt.sub (hi.2.2.1 x).hasFDerivAt
  have hb := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hD x).hasFDerivWithinAt) (fun x _ => ht x)
    (mem_univ q) (mem_univ (shift τ q v t))
  rw [dist_zero_right, norm_smul, norm_inv]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (norm_nonneg _))) ?_
  rw [shift, add_sub_cancel_left, norm_smul, ← mul_assoc, mul_comm _ δ, mul_assoc,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hmem.2.ne))]
  exact hsmall

/-- Endpoint derivative along slanted lines in spacetime, from the classical side. -/
theorem shift_slope (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (q v : E) :
    Tendsto (slope (fun t => X.x t (shift τ q v t)) τ) (𝓝[<] τ)
      (𝓝 (X.v τ q + A X τ q v)) := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio τ) (x := τ) (lt_irrefl τ)).mp
    (endpoint_velocity hτ hc hi q)
  have h2 : HasDerivAt (X.x τ ∘ shift τ q v) (A X τ q v) τ :=
    (hi.2.2.1 q).hasFDerivAt.comp_hasDerivAt_of_eq τ (shift_deriv q v) (shift_self q v).symm
  have h3 := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio τ) (x := τ) (lt_irrefl τ)).mp
    (h2.hasDerivWithinAt)
  have h := (h1.add h3).add (mixed_remainder hτ hc hi q v)
  rw [add_zero] at h
  apply h.congr
  intro t
  simp only [slope_def_module, Function.comp_apply, shift_self, Pi.sub_apply]
  rw [← smul_add, ← smul_add]
  congr 1
  abel

end ColdSheet.Three.Geometry
