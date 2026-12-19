/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Reference
import ColdSheet.Three.Before.Flow

/-! # A common Jacobian lower bound on variable bootstrap intervals

Restrict the moving-area argument to the interval where the rank bound
is known. Its constant depends only on upper bounds for the time and the
initial velocity divergence, and on the rank margin. -/
noncomputable section
open Set Real ColdSheet.Rank2 ColdSheet.Rank2.LabelFlow
open scoped ContDiff
namespace ColdSheet.Three.Density

lemma restrict_flow {B W H : ℝ → M3} {t T : ℝ} (h : LabelFlow B W H T) (ht : t ≤ T) :
    LabelFlow B W H t := by
  have hsub : Ico 0 t ⊆ Ico 0 T := Ico_subset_Ico_right ht
  have hsub' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht
  exact ⟨fun i j => (h.contA i j).mono hsub, fun i j => (h.contV i j).mono hsub,
    fun _ hs => h.derivA _ (hsub' hs),fun _ hs => h.derivV _ (hsub' hs),
    h.init,h.potential,fun _ hs => h.symm _ (hsub' hs),
    fun _ hs => h.poisson _ (hsub' hs),fun _ hs => h.pos _ (hsub hs)⟩

lemma trace_le_norm (L : Mat) : (coords L).trace ≤ 3 * ‖L‖ := by
  have hb (i : Fin 3) : coords L i i ≤ ‖L‖ := by
    rw [coords_apply]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans ((L.le_opNorm _).trans_eq
      (by rw [axes.norm_eq_one, mul_one]))
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three]
  linarith only [hb 0,hb 1,hb 2]

lemma trace_le_initial {K : Field} {φ : Potential} {Y : Sheet} {T : ℝ}
    (h : SmoothSheet K φ Y (Ico 0 T)) (hT : 0 < T) (q : E) :
    (vPath Y q 0).trace ≤ 9 * seminorm (Y.v 0) := by
  have h0 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hp := (h.2.1 0 h0).2.1
  have hc := slice_smooth h.2.2.2.1 h0
  obtain ⟨M,hM⟩ := hp.bounded hc.continuous
  have hd := derivative_le_seminorm hp hM (summable_smooth hc hp.derivative) q
  exact (trace_le_norm (DV Y 0 q)).trans
    ((mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))

lemma uniform_det_constant {R Θ c : ℝ} (hR : 0 < R) (hΘ : 0 ≤ Θ) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, t ≤ R → ∀ s ∈ Ico (0:ℝ) t,
      κ * (t-s) ∈ Ioc (0:ℝ) 1 ∧
      κ * (t-s) ≤ min (c^4 * exp (-(3 + √3*t + t*Θ + t^2/2))) 1 * ((t-s)/t) := by
  let m := fun t => min (c^4 * exp (-(3 + √3*t + t*Θ + t^2/2))) 1
  have hm (t : ℝ) : 0 < m t := lt_min (mul_pos (pow_pos hc _) (exp_pos _)) zero_lt_one
  refine ⟨m R/R,div_pos (hm R) hR,?_⟩
  intro t ht s hs
  have ht' := hs.1.trans_lt hs.2
  have hd := sub_pos.mpr hs.2
  have hmono : m R ≤ m t := by
    apply min_le_min _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
    apply exp_le_exp.mpr
    apply neg_le_neg
    exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)))
      (mul_le_mul_of_nonneg_right ht hΘ)) (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ ht'.le ht _) zero_le_two)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  have hdiv : (t-s)/R ≤ (t-s)/t := div_le_div_of_nonneg_left hd.le ht' ht
  have hle : (t-s)/t ≤ 1 := (div_le_one ht').mpr (sub_le_self _ hs.1)
  exact ⟨⟨mul_pos (hm R) (div_pos hd hR),mul_le_one₀ (min_le_right _ _)
    (div_pos hd hR).le (hdiv.trans hle)⟩,mul_le_mul hmono hdiv (div_pos hd hR).le (hm t).le⟩

theorem prefix_det {K : Field} (hk : TidalIdentity K) {R D c : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {φ : Potential} {Y : Sheet} {T t : ℝ},
      Classical K φ Y (Ico 0 T) → ContDiff ℝ ∞ φ → t ≤ T → t ≤ R →
      seminorm (Y.v 0) ≤ D → (∀ s ∈ Ico 0 t, ∀ q, c ≤ σ₂ (A Y s q)) →
      ∀ s ∈ Ico 0 t, κ * (t-s) ∈ Ioc (0:ℝ) 1 ∧ ∀ q, κ * (t-s) ≤ J Y s q := by
  obtain ⟨κ,hκ,hb⟩ := uniform_det_constant hR
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) hD) hc
  refine ⟨κ,hκ,?_⟩
  intro φ Y T t hY hφ ht hr hv hm s hs
  refine ⟨(hb t hr s hs).1,?_⟩
  intro q
  obtain ⟨H,hH⟩ := hY.labelFlow hφ hk q
  rw [← aPath_det]
  refine (hb t hr s hs).2.trans ((restrict_flow hH ht).det_lower hc zero_lt_one ?_ ?_ hs)
  · exact fun u hu _ => rankTwo_of_σ₂ _ hc.le (hm u hu q)
  · exact (trace_le_initial hY.1 ((hs.1.trans_lt hs.2).trans_le ht) q).trans
      (mul_le_mul_of_nonneg_left hv (by norm_num))

end ColdSheet.Three.Density
