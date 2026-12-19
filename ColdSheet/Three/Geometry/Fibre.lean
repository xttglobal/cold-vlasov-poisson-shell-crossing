/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Approach
import ColdSheet.Three.Geometry.Det
import ColdSheet.Three.Geometry.Inverse
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Common-image labels at the first crossing (Section 5.1)

The time-dependent inverse estimate survives a first-order perturbation of
both labels. Hence the velocity jump is separated from the sum of their
two tangent images. Orthogonal projection gives the common unit normal
and the speed bound at once, even without parametrising the fibre.
-/
noncomputable section
open Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

theorem inverse_before (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ t in 𝓝[<] τ, ∀ p q,
      k * (τ-t) * ‖p - q‖ ≤ ‖X.x t p - X.x t q‖ := by
  obtain ⟨c, hcpos, hj⟩ := hi.1
  obtain ⟨M, hm, hbound⟩ := endpoint_bound hτ hi
  obtain ⟨C,hC,hd⟩ := det_lower_uniform M hm
  refine ⟨c / C, div_pos hcpos hC, ?_⟩
  filter_upwards [hbound, Ioo_mem_nhdsLT hτ] with t hb ht
  have ht' := Ioo_subset_Ico_self ht
  refine lift_lower (hc.1.2.1 t ht').1 (smooth_slice hc ht')
    (fun x => (hc.2 t ht' x).ne') (mul_pos (div_pos hcpos hC) (sub_pos.mpr ht.2)) ?_
  intro x v
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
  exact (mul_le_mul_of_nonneg_right (hj t ht' x) (norm_nonneg _)).trans (hd _ (hb x) v)

lemma translate {f : Field} (hf : Lift f) {d : E} (hd : proj d = 0) (q : E) :
    f (q + d) = f q + d := by
  have h : f (q + d) - (q + d) = f q - q :=
    hf _ _ (by rw [proj_add, hd, add_zero])
  calc
    _ = f (q + d) - (q + d) + (q + d) := (sub_add_cancel _ _).symm
    _ = _ := by rw [h]; abel

lemma fibre_lower (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    {k : ℝ} (hInv : ∀ᶠ t in 𝓝[<] τ, ∀ p q, k * (τ-t) * ‖p - q‖ ≤ ‖X.x t p - X.x t q‖)
    {p q : E} (he : proj (X.x τ p) = proj (X.x τ q)) (u v : E) :
    k * ‖p - (q + (X.x τ p - X.x τ q))‖ ≤
      ‖(X.v τ p + A X τ p u) - (X.v τ q + A X τ q v)‖ := by
  let d := X.x τ p - X.x τ q
  have hd : proj d = 0 := by unfold d; rw [proj_sub, he, sub_self]
  have hp : Tendsto (shift τ p u) (𝓝[<] τ) (𝓝 p) := by
    simpa only [shift_self] using (shift_deriv (τ := τ) p u).continuousAt.continuousWithinAt
      (s := Iio τ) |>.tendsto
  have hq : Tendsto (shift τ q v) (𝓝[<] τ) (𝓝 q) := by
    simpa only [shift_self] using (shift_deriv (τ := τ) q v).continuousAt.continuousWithinAt
      (s := Iio τ) |>.tendsto
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := k) |>.mul
    (hp.sub (hq.add (tendsto_const_nhds (x := d)))).norm)
    (((shift_slope hτ hc hi p u).sub (shift_slope hτ hc hi q v)).norm) ?_
  filter_upwards [hInv, Ioo_mem_nhdsLT hτ] with t ht ht'
  have ht0 := sub_pos.mpr ht'.2
  have h := ht (shift τ p u t) (shift τ q v t + d)
  rw [translate (hc.1.2.1 _ (Ioo_subset_Ico_self ht')).1 hd] at h
  simp only [slope_def_module, shift_self, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_sub_comm t τ, abs_of_pos ht0, le_inv_mul_iff₀ ht0]
  rw [← mul_assoc, mul_comm (τ-t) k]
  refine h.trans_eq ?_
  congr 1
  unfold d
  abel

/-- A vector separated from all tangent corrections has a common normal witness. -/
lemma common_normal (L R : Mat) (z : E) {b : ℝ} (hb : 0 < b)
    (h : ∀ u v, b ≤ ‖z + L u - R v‖) :
    ∃ n : E, ‖n‖ = 1 ∧ (∀ u, ⟪n, L u⟫_ℝ = 0) ∧ (∀ v, ⟪n, R v⟫_ℝ = 0) ∧
      b ≤ ⟪n,z⟫_ℝ := by
  let W := LinearMap.range L.toLinearMap ⊔ LinearMap.range R.toLinearMap
  let w := W.starProjection z
  let r := z - w
  have hw : w ∈ W := W.starProjection_apply_mem z
  have hr (x : E) (hx : x ∈ W) : ⟪r,x⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (K := W) z x hx
  have hbr : b ≤ ‖r‖ := by
    obtain ⟨l, ⟨u, hu⟩, a, ⟨v, hv⟩, he⟩ := Submodule.mem_sup.mp hw
    change L u = l at hu
    change R v = a at hv
    have heq : r = z + L (-u) - R v := by
      unfold r
      rw [← he, map_neg, hu, hv]
      abel
    rw [heq]
    exact h (-u) v
  have hpos := hb.trans_le hbr
  refine ⟨‖r‖⁻¹ • r, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  · intro u
    rw [real_inner_smul_left, hr (L u) (Submodule.mem_sup_left ⟨u, rfl⟩), mul_zero]
  · intro v
    rw [real_inner_smul_left, hr (R v) (Submodule.mem_sup_right ⟨v, rfl⟩), mul_zero]
  · have hi : ⟪r,z⟫_ℝ = ‖r‖ * ‖r‖ := by
      have h0 := real_inner_self_eq_norm_mul_norm r
      conv_lhs at h0 => rhs; change z - w
      rwa [inner_sub_right, hr w hw, sub_zero] at h0
    rw [real_inner_smul_left, hi, inv_mul_cancel_left₀ hpos.ne']
    exact hbr

lemma singular_of_normal (L : Mat) {n : E} (hn : ‖n‖ = 1) (h : ∀ u, ⟪n, L u⟫_ℝ = 0) :
    jac L = 0 := by
  by_contra hne
  let e := jacEquiv L hne
  have he : ⟪n,e (e.symm n)⟫_ℝ = 0 := h _
  rw [e.apply_symm_apply, real_inner_self_eq_norm_sq, hn, one_pow] at he
  exact one_ne_zero he

/-- Lemma 5.1 on the actual quotient, with the normal oriented by the velocity jump. -/
theorem fibre (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ k : ℝ, 0 < k ∧ ∀ p q, proj p ≠ proj q → proj (X.x τ p) = proj (X.x τ q) →
      J X τ p = 0 ∧ J X τ q = 0 ∧
      ∃ n : E, ‖n‖ = 1 ∧ (∀ u, ⟪n, A X τ p u⟫_ℝ = 0) ∧
        (∀ v, ⟪n, A X τ q v⟫_ℝ = 0) ∧ k * td p q ≤ ⟪n, X.v τ p - X.v τ q⟫_ℝ := by
  obtain ⟨k, hk, hInv⟩ := inverse_before hτ hc hi
  refine ⟨k,hk,fun p q hpq he => ?_⟩
  let d := X.x τ p - X.x τ q
  have hd : proj (q + d) = proj q := by
    unfold d
    rw [proj_add, proj_sub, he, sub_self, add_zero]
  have hne : p ≠ q + d := fun h => hpq ((congrArg proj h).trans hd)
  have hpos := mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hb (u v : E) :
      k * ‖p - (q+d)‖ ≤ ‖X.v τ p - X.v τ q + A X τ p u - A X τ q v‖ := by
    refine (fibre_lower hτ hc hi hInv he u v).trans_eq ?_
    congr 1
    abel
  obtain ⟨n,hn,hl,hr,hs⟩ := common_normal _ _ _ hpos hb
  refine ⟨singular_of_normal _ hn hl, singular_of_normal _ hn hr, n, hn, hl, hr, ?_⟩
  have ht := td_le_norm_sub p (q + d)
  unfold td at ht
  rw [hd] at ht
  exact (mul_le_mul_of_nonneg_left ht hk.le).trans hs

end ColdSheet.Three.Geometry
