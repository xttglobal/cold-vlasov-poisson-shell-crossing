/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.WaveTime

/-! # The terminal wave bound under a logarithmic density gradient estimate -/
noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Density

variable {Γ φ : Potential} {K : Field} {Y : Sheet} {a T t M L B κ e C : ℝ}

lemma force_arithmetic {s d z : ℝ} (hm : 0 < M) (hb : 0 < B) (hk : 0 < κ)
    (_he : 0 < e) (hl : 1 ≤ L) (hs : s ∈ Ico a t) (hz : z ≤ M+e) (hz' : 0 ≤ z)
    (hd : κ*(t-s) * d ≤ B * (1 + M*(L+log (t-a)-log (t-s))) * z)
    (hC : B*(1+M)*(M+e)/κ ≤ C) :
    (t-s)*d ≤ C * (L+log (t-a)-log (t-s)) := by
  let w := L+log (t-a)-log (t-s)
  have hw : 1 ≤ w := by
    unfold w
    linarith only [hl,log_le_log (sub_pos.mpr hs.2) (sub_le_sub_left hs.1 t)]
  have h₁ : 1 + M*w ≤ (1+M)*w := by rw [add_mul,one_mul]; exact add_le_add hw le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hw))
  rw [div_mul_eq_mul_div,le_div_iff₀ hk,mul_comm _ κ,← mul_assoc]
  exact hd.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₁ hb.le) hz hz'
    (mul_nonneg hb.le (mul_nonneg (by positivity) (zero_le_one.trans hw)))).trans_eq
      (by unfold w; ring))

theorem terminal_from_density (hg : IsGreen Γ K) {M κ e : ℝ}
    (hm : 0 < M) (hk : 0 < κ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ 6*M^2 ≤ C ∧ ∀ {φ : Potential} {Y : Sheet} {T a L : ℝ},
      Classical K φ Y (Ico 0 T) → 0 < a → 1 ≤ L →
      C * ((C / L^2) * (L + 2)) < e → T-a ≤ C/L^2 →
      (∀ q, ‖A Y a q‖ ≤ M ∧ ‖DV Y a q‖ ≤ M) →
      (∀ t ∈ Ico a T, (∀ s ∈ Icc a t, ∀ q, ‖A Y s q - A Y a q‖ ≤ e) →
        ∀ s ∈ Ico a t, κ * (t-s) ∈ Ioc (0:ℝ) 1 ∧ (∀ q, κ*(t-s) ≤ J Y s q) ∧
          ∀ z, ‖fderiv ℝ (rho (Y.x s)) z‖ ≤ exp (M*(L+log (t-a)-log (t-s)))) →
      ∀ t ∈ Ico a T, ∀ q, ‖A Y t q - A Y a q‖ < e := by
  obtain ⟨B,hB,hlog⟩ := derivative_force_log hg
  let C := max (6*M^2) (max M (B*(1+M)*(M+e)/κ))
  have hmc : M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc := hm.trans_le hmc
  refine ⟨C,hc,le_max_left _ _,?_⟩
  intro φ Y T a L hy ha hl hsmall htime hb hρ
  apply deformation_bootstrap hy ha.le he
  intro t ht hnear q
  have hf (s : ℝ) (hs : s ∈ Ico a t) : (t-s) * ‖fderiv ℝ (F K (Y.x s)) q‖ ≤
      C * (L + log (t-a) - log (t-s)) := by
    obtain ⟨hκ,hdet,hD⟩ := hρ t ht hnear s hs
    have hs' : s ∈ Ico 0 T := ⟨ha.le.trans hs.1,hs.2.trans ht.2⟩
    have hw : 0 ≤ L + log (t-a) - log (t-s) := by
      linarith only [hl,log_le_log (sub_pos.mpr hs.2) (sub_le_sub_left hs.1 t)]
    have hu := hlog _ (hy.1.2.1 s hs').1 (slice_smooth hy.1.2.2.1 hs') _ _ hκ.1
      (mul_nonneg hm.le hw) hdet (fun z => (hD z).trans
        (le_mul_of_one_le_left (exp_pos _).le ((one_le_inv₀ hκ.1).mpr hκ.2))) q
    have hz : ‖A Y s q‖ ≤ M+e := by
      rw [add_comm]
      exact (norm_le_norm_sub_add _ _).trans
        (add_le_add (hnear s (Ico_subset_Icc_self hs) q) (hb q).1)
    exact force_arithmetic hm hB hk he hl hs hz (norm_nonneg _) hu
      ((le_max_right _ _).trans (le_max_right _ _))
  refine lt_of_le_of_lt (prefix_displacement hy ha ht hc.le (zero_le_one.trans hl) q
    ((hb q).2.trans hmc) hf) (lt_of_le_of_lt ?_ hsmall)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((sub_le_sub_right ht.2.le _).trans htime) (by linarith)) hc.le

lemma large_log (M : ℝ) :
    ∀ᶠ l : ℕ in atTop, 1 ≤ log l ∧ 2*√3*M^2 < (log l)^2 ∧ 6*M^2 ≤ (log l)^2 := by
  have ht : Tendsto (fun l : ℕ => log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun l : ℕ => (log l)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
  exact (ht.eventually (eventually_ge_atTop 1)).and
    ((hs.eventually (eventually_gt_atTop _)).and (hs.eventually (eventually_ge_atTop _)))

end ColdSheet.Three.Density
