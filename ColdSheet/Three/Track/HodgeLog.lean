/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Hodge
import ColdSheet.Three.Density.Commutator

/-! Recover a label derivative by testing at one small dyadic step. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density.Track

variable {Γ : Potential} {K g Y : Field} {C R L H M : ℝ}

lemma derivative_step {Z : Field} {Q : E → Mat} {n : ℕ}
    (hd : Differentiable ℝ Z) (hh : HolderBound Q (1/2) H)
    (he : ∀ x, ‖fderiv ℝ Z x - Q x‖ ≤ R) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hs : H * scale n ^ (1/2:ℝ) ≤ R) (hC : 0 ≤ C)
    (hstep : ∀ x v : E, ‖v‖ = 1 → ‖Z (x + scale n • v) - Z x‖ ≤ C * scale n)
    (x : E) : ‖Q x‖ ≤ C + 4*R := by
  have hbound : ‖fderiv ℝ Z x‖ ≤ C + 3*R := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have hm (u) (hu : u ∈ Icc 0 (scale n)) :
        ‖fderiv ℝ Z (x+u • v) v - fderiv ℝ Z x v‖ ≤ 3 * R := by
      let y := x+u • v
      have htd : td y x ≤ scale n := by
        refine (td_le_norm_sub _ _).trans ?_
        rw [show y = x+u • v from rfl,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hu.1,hv,mul_one]
        exact hu.2
      have hq := (hh y x).trans ((mul_le_mul_of_nonneg_left
        (rpow_le_rpow (td_nonneg y x) htd (by norm_num)) hH).trans hs)
      have hb : ‖fderiv ℝ Z y - fderiv ℝ Z x‖ ≤ 3*R := by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (Q y) _).trans ?_
        refine (add_le_add (he y) ((norm_sub_le_norm_sub_add_norm_sub _ (Q x) _).trans
          (add_le_add hq ((norm_sub_rev _ _).le.trans (he x))))).trans_eq (by ring)
      rw [← sub_apply]
      simpa only [hv,mul_one] using ContinuousLinearMap.le_of_opNorm_le _ hb v
    apply (mul_le_mul_iff_right₀ (scale_pos n)).mp
    exact (direction_by_step (scale_pos n) x v hd hm).trans
      ((add_le_add (hstep x v hv) le_rfl).trans_eq (by ring))
  exact (norm_le_norm_sub_add (Q x) (fderiv ℝ Z x)).trans
    ((add_le_add ((norm_sub_rev _ _).le.trans (he x)) hbound).trans_eq (by ring))

theorem hodge_log (hg : IsGreen Γ K) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g Y : Field) (Q : E → Mat) (R H L : ℝ),
      Periodic3 g → ContDiff ℝ ∞ g → Differentiable ℝ Y → (∀ q, ‖fderiv ℝ Y q‖ ≤ M) →
      0 ≤ R → 0 ≤ H → 0 ≤ L → H ≤ R*exp L →
      (∀ x i j, ‖dc (coords (fderiv ℝ g x)) i j‖ ≤ R) →
      (∀ x, ‖fderiv ℝ (g ∘ Y) x - Q x‖ ≤ R) → HolderBound Q (1/2) H →
      ∀ q, ‖Q q‖ ≤ C * R * (1+L) := by
  obtain ⟨C,hC,hinc⟩ := hodge_increment hg
  let G := (2+(log 2)⁻¹) / (1/2)
  have h2 : 0 < log 2 := log_pos one_lt_two
  have hG : 0 < G := by unfold G; positivity
  refine ⟨C*(1+M)*G+4,by positivity,?_⟩
  intro g Y Q R H L hp hc hd hY hR hH hL hex hu he hh q
  obtain ⟨n,hn,hn'⟩ := holder_scale (α := 1/2) (by constructor <;> norm_num) hR hL hex
  let D := C*R*((1+M)*(1+n))
  have hD : 0 ≤ D := by unfold D; positivity
  refine (derivative_step ((hc.differentiable (by simp)).comp hd) hh he hR hH hn hD ?_ q).trans ?_
  swap
  · have hs := mul_le_mul_of_nonneg_left hn' (show 0 ≤ C*R*(1+M) by positivity)
    change C*R*(1+M)*(1+n) ≤ C*R*(1+M)*(G*(1+L)) at hs
    unfold D
    linarith only [hs,mul_nonneg hR hL]
  intro x v hv
  let z := x + scale n • v
  have hz := lip_sub hd hY z x
  rw [show z = x + scale n • v from rfl,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (scale_pos _).le,hv,mul_one] at hz
  have h := hinc g hp hc R hR hu (Y x) (Y z - Y x) n
  rw [add_sub_cancel] at h
  refine h.trans ?_
  have hp' := scale_pos n
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))) (mul_nonneg hC.le hR)).trans ?_
  unfold D
  linarith only [show 0 ≤ C*R*M*scale n by positivity,show 0 ≤ C*R*n*scale n by positivity]

end ColdSheet.Three.Density.Track
