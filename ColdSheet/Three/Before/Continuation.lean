/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Power
import ColdSheet.Three.Before.Deformation
import ColdSheet.Three.Before.Uniform
import ColdSheet.Three.Before.Results
import ColdSheet.Three.Local.Restart

/-! # The continuation criterion with a positive Jacobian floor

On a fixed determinant slab the Eulerian estimate grows only logarithmically
in the Hölder norm. The layer cancellation is unnecessary here. -/
noncomputable section
open Set Real MeasureTheory
open scoped ContDiff
namespace ColdSheet.Three
open BeforeTime
variable {Γ φ : Potential} {K : Field} {M j α T : ℝ} {X : Sheet}

theorem force_fixed_floor (hg : IsGreen Γ K) (hα : α ∈ Ioo (0:ℝ) 1) (hM : 0 < M)
    (hj : 0 < j) :
    ∃ k : ℝ, 0 < k ∧ ∀ H : ℝ, exp 1 ≤ H → ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
      (∀ q, ‖fderiv ℝ Y q‖ ≤ M) → (∀ q, j ≤ jac Y q) → HolderBound (fderiv ℝ Y) α H →
      HolderBound (fderiv ℝ (F K Y)) α (k*H*log H) ∧
      ∀ q, ‖fderiv ℝ (F K Y) q‖ ≤ k*log H := by
  obtain ⟨B,hB,hest⟩ := Density.tidal_holder hg hα
  obtain ⟨C,hC,hC'⟩ := det_quadratic
  obtain ⟨D,hD,hD'⟩ := min_quadratic
  let a := densityCost C D M j α
  have ha : 0 < a := densityCost_pos hC hD hM hj _
  let Z := B*j⁻¹*(2+|log (j*a)|)
  let W := B*a*M^α*M
  have hz : 0 < Z := by unfold Z; positivity
  have hw : 0 < W := by unfold W; positivity
  refine ⟨Z+W+Z*M,by positivity,?_⟩
  intro H hH Y hy hc hm hdet hh
  have hp := (exp_pos 1).trans_le hH
  have hh₁ : 1 ≤ log H := (log_exp 1).symm.le.trans (log_le_log (exp_pos _) hH)
  let L := |log (j*a)| + log H
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (zero_le_one.trans hh₁)
  have hlog : a * H ≤ j⁻¹ * exp L := by
    rw [le_inv_mul_iff₀ hj,← mul_assoc,← log_le_iff_le_exp (by positivity),
      log_mul (mul_pos hj ha).ne' hp.ne']
    exact add_le_add (le_abs_self _) le_rfl
  obtain ⟨h₁,h₂⟩ := pull_tidal hg hα.1.le hB hest hC hD hM hj hp.le
    (hD' _ hM) (hC' _ hM) hy hc hm hdet hh hL hlog
  have hu : B*j⁻¹*(1+L) ≤ Z*log H := by
    unfold Z L
    rw [mul_assoc (B*j⁻¹)]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [hh₁,mul_le_mul_of_nonneg_left hh₁ (abs_nonneg (log (j*a)))]) (by positivity)
  have kk : Z+W ≤ Z+W+Z*M := le_add_of_nonneg_right (by positivity)
  constructor
  · intro p q
    refine (h₁ p q).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (td_nonneg _ _) _))
    rw [mul_right_comm (Z+W+Z*M)]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    exact (add_le_add hu (le_mul_of_one_le_right hw.le hh₁)).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right kk (zero_le_one.trans hh₁))
  · intro q
    refine (h₂ q).trans ((mul_le_mul_of_nonneg_right hu hM.le).trans ?_)
    rw [mul_right_comm Z]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (zero_le_one.trans hh₁)

lemma bounded_force_fixed_floor (hg : IsGreen Γ K) (hX : Classical K φ X (Ico 0 T))
    (hT : 0 < T) (hj : 0 < j) (hM : 0 < M)
    (hdet : ∀ t ∈ Ico 0 T, ∀ q, j ≤ J X t q) (hm : ∀ t ∈ Ico 0 T, ∀ q, ‖A X t q‖ ≤ M)
    (α : ℝ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ w : ℝ → ℝ, IntegrableOn w (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ q, ‖fderiv ℝ (F K (X.x t)) q‖ ≤ w t) ∧
      ∀ t ∈ Ico 0 T, HolderBound (fderiv ℝ (F K (X.x t))) α (w t) := by
  obtain ⟨k,hk,hk'⟩ := force_fixed_floor hg hα hM hj
  have hs (t) (ht : t ∈ Ico 0 T) (H) (hH : exp 1 ≤ H) (ha : HolderBound (A X t) α H) :=
    hk' _ hH _ (hX.1.2.1 t ht).1 (slice_smooth hX.1.2.2.1 ht) (hm t ht) (hdet t ht) ha
  have hf (t) (ht : t ∈ Ico 0 T) (H) (hH : exp 1 ≤ H) (ha : HolderBound (A X t) α H) :
      HolderBound (accelDeriv K X t) α (k*T*H*log H/(T-t)) := by
    have hHp : 1 ≤ H := (one_le_exp zero_le_one).trans hH
    intro p q
    refine ((hs t ht H hH ha).1 p q).trans (mul_le_mul_of_nonneg_right ?_
      (rpow_nonneg (td_nonneg _ _) _))
    rw [le_div_iff₀ (sub_pos.mpr ht.2)]
    exact (mul_le_mul_of_nonneg_left (sub_le_self T ht.1)
      (mul_nonneg (mul_nonneg hk.le (zero_le_one.trans hHp)) (log_nonneg hHp))).trans_eq (by ring)
  obtain ⟨H,hH,ha⟩ := deformation_holder hX.1 hT hα.2.le (mul_pos hk hT).le hf
  refine ⟨fun _ => max (k*H*log H) (k*log H),integrableOn_const measure_Ico_lt_top.ne,?_,?_⟩
  · exact fun t ht q => ((hs t ht H hH (ha t ht)).2 q).trans (le_max_right _ _)
  · exact fun t ht p q => ((hs t ht H hH (ha t ht)).1 p q).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (td_nonneg _ _) _))

theorem regular_of_fixed_floor (hg : IsGreen Γ K) (hφ : Datum φ) (hT : 0 < T)
    (hX : Classical K φ X (Ico 0 T))
    (hj : ∃ j : ℝ, 0 < j ∧ ∀ t ∈ Ico 0 T, ∀ q, j ≤ J X t q) : UniformRegular X T := by
  obtain ⟨j,hj,hj'⟩ := hj
  have hb (t) (ht : t ∈ Ico 0 T) (q : E) : j/T*(T-t) ≤ J X t q := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ ht.1) (div_pos hj hT).le) ?_
    rw [div_mul_cancel₀ _ hT.ne']
    exact hj' t ht q
  obtain ⟨M,hM,ha⟩ := bounded_deformation hg hφ hT hX ⟨_,div_pos hj hT,hb⟩
  obtain ⟨hc,hi⟩ := close_inputs hg hX hT ⟨_,div_pos hj hT,hb⟩
    (bounded_force_fixed_floor hg hX hT hj hM hj' ha)
  have he (t) (ht : t ∈ Ico 0 T) := close_eq hX.1 ht
  have hj'' (t) (ht : t ∈ Ico 0 T) (q : E) : j ≤ J (closeSheet K X) t q := by
    rw [J,A,(he t ht).1]
    exact hj' _ ht q
  obtain ⟨B,α,j',hB,hα,hj₀,hs⟩ := uniformRegular_of_inputs hT hc hi ⟨j,hj,hj''⟩
  refine ⟨B,α,j',hB,hα,hj₀,fun t ht => ?_⟩
  simpa only [J,A,DV,(he t ht).1,(he t ht).2] using hs t ht

theorem firstCrossing_complete (hg : IsGreen Γ K) : FirstCrossing K :=
  firstCrossing hg (classicalStart hg) fun _ hφ _ _ hT hX hj =>
    classicalRestart hg hT hX (regular_of_fixed_floor hg hφ hT hX hj)

end ColdSheet.Three
