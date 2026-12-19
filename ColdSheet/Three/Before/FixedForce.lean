/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.TraceLimit
import ColdSheet.Three.Before.RankRecover
import ColdSheet.Three.Geometry.Contact

/-! # Integrable force derivative before the crossing

Choose a slightly larger exponent on the deformation than the one
required on the acceleration. The resulting negative moment of the
distance is integrable up to the terminal time. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff Topology
namespace ColdSheet.Three.BeforeTime
open Geometry
variable {K Y G : Field} {Γ χ : Potential} {M m a β B c W R C τ : ℝ}

lemma normal_difference (hc : ContDiff ℝ ∞ Y) (hj : ∀ u, 0 < ColdSheet.Three.jac Y u)
    (hR : 0 ≤ R) (hr : ∀ u, ‖recover (fderiv ℝ Y u)‖ ≤ R)
    {v : E} (hU : HolderBound (U Y v) a B) (hB : 0 ≤ B) (hba : β ≤ a)
    {p q : E} (hd : 0 < td p q) :
    ‖(∫ u, normalPart Y p v u ∂dq) - (∫ u, normalPart Y q v u ∂dq)‖ ≤ R*B*td p q^β := by
  rw [← integral_sub (integrable_dq_cont (normal_cont hc hj p v))
    (integrable_dq_cont (normal_cont hc hj q v))]
  have h₁ := (hU p q).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hd (td_le_one p q) hba) hB)
  refine le_trans (norm_integral_le_of_norm_le
    (integrable_const (μ := dq) (R*B*td p q^β)) ?_) (by simp)
  exact Eventually.of_forall fun u => by
    rw [normalPart,normalPart,← map_sub,sub_sub_sub_cancel_right]
    exact ((contact _).le_of_opNorm_le (contact_norm (hr u)) _).trans
      ((mul_le_mul_of_nonneg_left h₁ hR).trans_eq (mul_assoc _ _ _).symm)

lemma fixed_estimate (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : ContDiff ℝ ∞ Y) (hy : Lift Y) (hj : ∀ u, 0 < ColdSheet.Three.jac Y u)
    (hb : 0 < β) (hba : β ≤ a) (ha : a ≤ 1)
    (hM : 0 < M) (hR : 0 < R) (hB : 0 < B) (hC : 0 < C)
    (hm : ∀ u, ‖fderiv ℝ Y u‖ ≤ M) (hh : HolderBound (fderiv ℝ Y) a B)
    (hr : ∀ u, ‖recover (fderiv ℝ Y u)‖ ≤ R)
    (hv : ∀ u v, ‖recover (fderiv ℝ Y u) - recover (fderiv ℝ Y v)‖ ≤
      R * ‖fderiv ℝ Y u - fderiv ℝ Y v‖)
    (hw : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ p q,
      (∫ u, radius ε Y p q u ^ (a-β-3) ∂dq) ≤ W)
    (hK : ∀ ε ∈ Ioc (0:ℝ) 1, let G := softened K χ ε
      ∀ x r, 0 < r → r ≤ ε + td x 0 →
      ‖G x‖ ≤ C/r^2 ∧ ‖fderiv ℝ G x‖ ≤ C/r^3 ∧
      ∀ y d, 0 < d → r ≤ ε + td y 0 → td x y ≤ M*d →
        ‖G x - G y‖ ≤ C * min 1 (d/r) / r^2 ∧
        ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ C * min 1 (d/r) / r^3)
    {p q v : E} (hd : 0 < td p q) (hv' : ‖v‖ = 1) :
    ‖fderiv ℝ (F K Y) p v-fderiv ℝ (F K Y) q v‖ ≤
      (2*tanCost M (C*(1+M)) R B * B * W + R*B) * td p q ^ β := by
  have hu : Continuous (U Y v) := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hU : HolderBound (U Y v) a B := by
    intro x y
    have h := (fderiv ℝ Y x-fderiv ℝ Y y).le_of_opNorm_le (hh x y) v
    rw [hv',mul_one] at h
    exact h
  have h₀ := normal_difference hc hj hR.le hr hU hB.le hba hd
  have hlip := lift_td_lip hy (C := M) (fun x y =>
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc.differentiable (by simp) z) (fun z _ => hm z) (mem_univ y) (mem_univ x))
  apply le_of_tendsto ((total_limit hg hχ hy hc hj p v).sub (total_limit hg hχ hy hc hj q v)).norm
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε he
  have hG := (softBounds hg hχ).1 ε he.1
  have hs := fixed_tangent (hG.of_le (by simp)) (softened_periodic hg.2.1 χ ε)
    (hc.of_le (by simp)) hy hM.le hC.le hR.le hB.le hB.le hb hba ha he hm hlip hh
    (rec_cont hc hj) hr hv hu hU (hK ε he) hd
  have ht : 0 < tanCost M (C*(1+M)) R B := tanCost_pos hM.le (mul_pos hC (by positivity)) hR hB.le
  have hI := mul_le_mul_of_nonneg_left (add_le_add (hw ε he p q) (hw ε he p q))
    (show 0 ≤ tanCost M (C*(1+M)) R B * B * td p q ^ β by exact mul_nonneg (mul_pos ht hB).le (rpow_nonneg hd.le _))
  dsimp only [totalPart]
  rw [add_sub_add_comm,← integral_sub (tangent_int hc hj hG p v) (tangent_int hc hj hG q v)]
  exact (norm_add_le _ _).trans ((add_le_add (hs.trans hI) h₀).trans_eq (by ring))

lemma force_periodic (hg : IsGreen Γ K) (hy : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hj : ∀ u, 0 < ColdSheet.Three.jac Y u) : Periodic3 (F K Y) := by
  have hb := hy.bijective hc hj
  rw [force_convolution hg hy hc hj hb]
  exact fun p q h => convolution_periodic (hy.rho_periodic hb) _ _ (hy.proj_eq h)

theorem integrable_force (hg : IsGreen Γ K) (hc : 0 < c)
    (hb : 0 < β) (hba : β < a) (ha : a < 1)
    (hM : 0 < M) (hm : 0 < m) (hB : 0 < B) :
    ∃ V W : ℝ, 0 < V ∧ 0 < W ∧ ∀ τ : ℝ, 0 < τ → ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
      (∀ q, ‖fderiv ℝ Y q‖ ≤ M) → (∀ q, m ≤ σ₂ (fderiv ℝ Y q)) →
      (∀ q, c*τ ≤ ColdSheet.Three.jac Y q) → HolderBound (fderiv ℝ Y) a B →
      HolderBound (fderiv ℝ (F K Y)) β (V*τ^((a-β)/6-1) + W) := by
  obtain ⟨χ,hχ⟩ := Kernel.mollifier_exists
  obtain ⟨R,hR,hR'⟩ := recover_rank hm M
  obtain ⟨C,hC,hK⟩ := kernel_diff hg.2.1 (softBounds hg hχ) hM.le
  obtain ⟨W,hW,hW'⟩ := improved_moment (a := a-β) ⟨sub_pos.mpr hba,by linarith⟩ hc
  have ht : 0 < tanCost M (C*(1+M)) R B := tanCost_pos hM.le (mul_pos hC (by positivity)) hR hB.le
  refine ⟨2*tanCost M (C*(1+M)) R B * B * W,R*B,mul_pos (mul_pos (mul_pos zero_lt_two ht) hB) hW,mul_pos hR hB,?_⟩
  intro τ hτ Y hy hc' hL hs hj hh p q
  have hp (u) := (mul_pos hc hτ).trans_le (hj u)
  have hr (u) := (hR' _ (hL u) (hs u)).1
  have hv (u v) := (hR' _ (hL u) (hs u)).2 _ (hL v) (hs v)
  have hu : 0 ≤ (2*tanCost M (C*(1+M)) R B * B * W * τ^((a-β)/6-1)+R*B)*td p q^β :=
    mul_nonneg (by unfold tanCost; positivity) (rpow_nonneg (td_nonneg _ _) _)
  rcases (td_nonneg p q).eq_or_lt with h|h
  · have he := (td_zero_iff _ _).mp h.symm
    rw [(force_periodic hg hy hc' hp).derivative _ _ he,sub_self,norm_zero]
    exact hu
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hu
  intro v hv'
  rw [sub_apply, mul_assoc _ W]
  exact fixed_estimate hg hχ hc' hy hp hb hba.le ha.le hM hR hB hC hL hh hr hv
    (hW' τ hτ Y hy hc' hj) hK h hv'

end ColdSheet.Three.BeforeTime
