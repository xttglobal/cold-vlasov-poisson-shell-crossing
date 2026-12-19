/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Stability
import ColdSheet.Three.Before.Maximal

/-! # Agreement on the common smooth interval -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace ColdSheet.Three
variable {Γ φ : Potential} {K : Field}

theorem motionAgreement (hg : IsGreen Γ K) {X Y : Sheet} {S U : ℝ}
    (hx : LocalMotion K X S) (hy : LocalMotion K Y U)
    (h₀ : X.x 0 = Y.x 0) (h₀' : X.v 0 = Y.v 0) (T : ℝ)
    (hT : T ∈ Ico 0 S) (hT' : T ∈ Ico 0 U) : X.x T = Y.x T ∧ X.v T = Y.v T := by
  obtain ⟨M₁,h₁,hX⟩ := hx.spatial_bounds hg hT.2
  obtain ⟨M₂,_,hY⟩ := hy.spatial_bounds hg hT'.2
  let M := max M₁ M₂
  let x := fun t q => X.x t q-Y.x t q
  let v := fun t q => X.v t q-Y.v t q
  let G := fun t q => ‖x t q‖^2+‖v t q‖^2
  have h0 : G 0 = 0 := by
    funext q
    simp [G,x,v,h₀,h₀']
  have hp : Periodic3 (G T) := by
    intro p q he
    obtain ⟨hl,hv,_⟩ := hx.1 T hT
    obtain ⟨hl',hv',_⟩ := hy.1 T hT'
    have he' : x T p = x T q := by
      have ha := hl p q he
      have hb := hl' p q he
      dsimp only at ha hb
      dsimp only [x]
      rw [sub_eq_iff_eq_add.mp ha,sub_eq_iff_eq_add.mp hb,add_sub_add_right_eq_sub,
        sub_sub_sub_cancel_right]
    simp only [G,he',v,hv p q he,hv' p q he]
  have h := motionStability hg hx hy hT hT' (M := M) (h₁.trans (le_max_left _ _))
    (fun t ht z => ⟨(hX t ht z).1.trans (le_max_left _ _),(hX t ht z).2.trans (le_max_left _ _)⟩)
    (fun t ht z => (hY t ht z).2.trans (le_max_right _ _))
  have hn (q : E) : 0 ≤ G T q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc : Continuous (G T) := by
    have cx := (slice_smooth hx.2.1 hT).continuous.sub (slice_smooth hy.2.1 hT').continuous
    have cv := (slice_smooth hx.2.2.1 hT).continuous.sub (slice_smooth hy.2.2.1 hT').continuous
    exact (cx.norm.pow 2).add (cv.norm.pow 2)
  change (∫ q, G T q ∂dq) ≤ Real.exp _ * (∫ q, G 0 q ∂dq) at h
  rw [h0] at h
  simp only [Pi.zero_apply,integral_zero,mul_zero] at h
  have he := hp.zero_of_ae hc ((integral_eq_zero_iff_of_nonneg hn (integrable_dq_cont hc)).mp
    (le_antisymm h (integral_nonneg hn)))
  have hz (q : E) : x T q = 0 ∧ v T q = 0 := by
    have hh : ‖x T q‖^2+‖v T q‖^2 = 0 := congrFun he q
    simpa only [sq_eq_zero_iff,norm_eq_zero] using
      (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hh
  exact ⟨funext fun q => sub_eq_zero.mp (hz q).1,funext fun q => sub_eq_zero.mp (hz q).2⟩

theorem classicalAgreement (hg : IsGreen Γ K) : ClassicalAgreement K φ := by
  intro S U X Y hx hy
  exact motionAgreement hg hx.motion hy.motion (hx.1.1.1.trans hy.1.1.1.symm)
    (hx.1.1.2.trans hy.1.1.2.symm)

end ColdSheet.Three
