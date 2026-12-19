/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Residual
import ColdSheet.Three.Track.HodgeLog
import ColdSheet.Three.Local.Physical

/-! Stability of a polynomial approximate solution. Only one factor of the
inverse minimum Jacobian occurs in passing from the residual to the force. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density.Track

variable {Γ : Potential} {K Y T : Field} {P B : E → Mat} {M R d H L : ℝ}

lemma pullback (hg : IsGreen Γ K)
    (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hp : ∀ q, 0 < jac Y q)
    (ht : Periodic3 T) (hs : ContDiff ℝ ∞ T) :
    ∃ g : Field, Periodic3 g ∧ ContDiff ℝ ∞ g ∧
      (∀ q, fderiv ℝ (g ∘ Y) q = fderiv ℝ (F K Y) q - fderiv ℝ T q) ∧
      ∀ q i j, residual (fderiv ℝ Y q) (fderiv ℝ T q) i j =
        -(jac Y q * dc (coords (fderiv ℝ g (Y q))) i j) := by
  let g := (F K Y - T) ∘ Function.invFun Y
  have hb := hy.bijective hc hp
  have hf := Local.force_smooth hg hy hc hp
  have hg' : ContDiff ℝ ∞ g := (hf.sub hs).comp (smooth_inverse hc hp hb)
  have he : ∀ q, fderiv ℝ (g ∘ Y) q = fderiv ℝ (F K Y) q - fderiv ℝ T q := by
    intro q
    have hc' : g ∘ Y = F K Y - T := funext fun x => by
      simp only [g,Function.comp_apply,Function.leftInverse_invFun hb.1 x]
    rw [hc']
    exact fderiv_sub (hf.differentiable (by simp) q) (hs.differentiable (by simp) q)
  refine ⟨g,?_,hg',he,?_⟩
  · intro p q h
    have he' : proj (Function.invFun Y p) = proj (Function.invFun Y q) := by
      have hi := congrArg proj (hy.inv hb p q h)
      rw [proj_sub,proj_sub,h] at hi
      exact sub_left_inj.mp hi
    simp only [g,Function.comp_apply,Pi.sub_apply,force_periodic hg.2.1 hy _ _ he',ht _ _ he']
  intro q i j
  have h := he q
  rw [fderiv_comp q (hg'.differentiable (by simp) _) (hc.differentiable (by simp) _)] at h
  have hd := residual_pull (D := fderiv ℝ g (Y q)) (physical_zero hg hy hc hp q) i j
  rwa [h,sub_sub_cancel] at hd

theorem defect_bound (hg : IsGreen Γ K) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y T : Field) (P B : E → Mat) (R d H L : ℝ),
      Lift Y → ContDiff ℝ ∞ Y → Periodic3 T → ContDiff ℝ ∞ T →
      0 ≤ R → 0 < d → d ≤ 1 → 0 ≤ H → 0 ≤ L → H ≤ R*exp L →
      (∀ q, d ≤ jac Y q) → (∀ q, ‖fderiv ℝ Y q‖ ≤ M) → (∀ q, ‖fderiv ℝ T q‖ ≤ M) →
      (∀ q, ‖P q‖ ≤ M) → (∀ q, ‖B q‖ ≤ M) → (∀ q i j, residual (P q) (B q) i j = 0) →
      (∀ q, ‖fderiv ℝ Y q - P q‖ ≤ R) → (∀ q, ‖fderiv ℝ T q - B q‖ ≤ R) →
      HolderBound (fderiv ℝ (F K Y) - B) (1/2) H →
      ∀ q, ‖fderiv ℝ (F K Y) q - B q‖ ≤ C * R / d * (1+L) := by
  obtain ⟨D,hD,hlog⟩ := hodge_log hg hM
  obtain ⟨C,hC,hres⟩ := residual_lip M
  refine ⟨D*(C+1),by positivity,?_⟩
  intro Y T P B R d H L hy hc ht hs hR hd hd' hH hL hex hj hY hT hP hB he hp hb hh q
  have hj' (x) := hd.trans_le (hj x)
  obtain ⟨g,hg₁,hg₂,hg₃,hg₄⟩ := pullback hg hy hc hj' ht hs
  have hr : R ≤ (C+1)*R/d := by
    apply (le_div_iff₀ hd).mpr
    exact (mul_le_of_le_one_right hR hd').trans (le_mul_of_one_le_left hR (by linarith))
  have hdc (x i j) : ‖dc (coords (fderiv ℝ g x)) i j‖ ≤ (C+1)*R/d := by
    obtain ⟨p,rfl⟩ := (hy.bijective hc hj').2 x
    have hu := hres _ _ _ _ (hP p) (hB p) (hY p) (hT p) (he p) i j
    rw [hg₄,norm_neg,norm_mul,Real.norm_of_nonneg (hj' p).le] at hu
    rw [le_div_iff₀ hd,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hj p) (norm_nonneg _)).trans
      (hu.trans (mul_le_mul (by linarith) (max_le (hp p) (hb p))
        (le_max_of_le_left (norm_nonneg _)) (by positivity)))
  have ha (x) : ‖fderiv ℝ (g ∘ Y) x - (fderiv ℝ (F K Y) - B) x‖ ≤ (C+1)*R/d := by
    rw [hg₃,Pi.sub_apply,sub_sub_sub_cancel_left,norm_sub_rev]
    exact (hb x).trans hr
  refine (hlog g Y _ _ H L hg₁ hg₂ (hc.differentiable (by simp)) hY (hR.trans hr) hH hL
    (hex.trans (mul_le_mul_of_nonneg_right hr (exp_pos L).le)) hdc ha hh q).trans_eq ?_
  ring

end ColdSheet.Three.Density.Track
