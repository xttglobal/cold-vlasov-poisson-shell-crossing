/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.Barrier
import ColdSheet.Three.Approx.Cost
import ColdSheet.Three.Density.Material
import ColdSheet.Three.Before.Stretch

/-! # Hölder control for the three-halves Jacobian floor
Use the a priori stretch bound in the weaker form M/l. Choosing spatial
exponent 1/24 leaves a time singularity of order 7/4 before logarithms. -/
noncomputable section
open Real Set ColdSheet.Three.BeforeTime
open scoped ContDiff
namespace ColdSheet.Three.Approx
open Density
variable {Γ φ : Potential} {Y K : Field} {X : Sheet} {M C D H l α T c : ℝ}

theorem force_holder (hg : IsGreen Γ K) (hM : 0 < M) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H l : ℝ), exp 1 ≤ H → 0 < l → ∀ Y : Field, Lift Y →
      ContDiff ℝ ∞ Y → (∀ q, ‖fderiv ℝ Y q‖ ≤ M/l ∧ l ≤ jac Y q) →
      HolderBound (fderiv ℝ Y) α H →
      HolderBound (fderiv ℝ (F K Y)) α (C * H * log H * (1+|log l|) * l^(-1-4*α)) := by
  obtain ⟨B,hB,ht⟩ := tidal_cost hg hM hα
  obtain ⟨C,hC,hb⟩ := convolution_bracket hg hα
  obtain ⟨D,hD,hd⟩ := min_quadratic
  refine ⟨6*C*B*(D*M^2)^α*M^α,by positivity,?_⟩
  intro H l hH hl Y hy hc hm hh
  have hp (q) := hl.trans_le (hm q).2
  have hbij := hy.bijective hc hp
  have hH' := (exp_pos _).trans_le hH
  have hm' (q) := (hm q).1
  have hlow := inverse_lip hy hc hbij hD (div_pos hM hl) hl hm' (fun q => (hm q).2) (hd _ (div_pos hM hl))
  let U := B*l⁻¹*log H*(1+|log l|)
  have hu (z) : l⁻¹ + ‖fderiv ℝ (convolution K (rho Y)) z‖ ≤ U := ht H l hH hl Y hy hc hm hh z
  have hle : l⁻¹ ≤ U := (le_add_of_nonneg_right (norm_nonneg _)).trans (hu 0)
  have hu' (z) := (le_add_of_nonneg_left (inv_pos.mpr hl).le).trans (hu z)
  have hU := (inv_pos.mpr hl).le.trans hle
  have hρ (z) : ‖rho Y z‖ ≤ U := by
    rw [rho,Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le)]
    exact (inv_anti₀ hl (hm _).2).trans hle
  have he : 6*C*B*(D*M^2)^α*M^α * H * log H * (1+|log l|) * l^(-1-4*α) =
      3*(C*(U+U)*(H*(D*(M/l)^2/l)^α))*(M/l)^α := by
    unfold U
    have he : D*(M/l)^2/l = D*M^2/l^3 := by field_simp
    rw [he,rpow_sub hl,rpow_neg hl.le,rpow_one,
      div_rpow (by positivity) (by positivity), div_rpow hM.le hl.le,
      ← rpow_natCast_mul hl.le, mul_comm (↑(3:ℕ) : ℝ) α,rpow_mul_natCast hl.le,
      show (4:ℝ)*α = α*↑(4:ℕ) by norm_num; ring,rpow_mul_natCast hl.le]
    field_simp
    <;> ring
  rw [he]
  refine sum_bound hg hy hc hp hα.1 (div_pos hM hl) (by positivity) hm' ?_
  intro v hv i
  obtain ⟨hp',hc',hh'⟩ := transport_est hy hc hbij hp hα.1 (by positivity) hH'.le hh hlow v hv i
  exact hb _ _ (hy.rho_periodic hbij) (rho_smooth hc hp hbij) hp' hc' _ _ _
    hU hU (by positivity) hρ hu' hh'

lemma stretch_floor (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 T))
    (hT : 0 < T) (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Ico 0 T, ∀ q, ‖A X s q‖ ≤ M / (c*(T-s)^((3:ℝ)/2)) := by
  obtain ⟨B,hB,hb⟩ := stretch_bound hg hφ hx
  refine ⟨B*c*T^((9:ℝ)/8),by positivity,fun s hs q => ?_⟩
  have hτ := sub_pos.mpr hs.2
  refine (hb s hs q).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [mul_mul_mul_comm,← rpow_add hτ,show -(3:ℝ)/8+3/2 = 9/8 by norm_num]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hτ.le (sub_le_self _ hs.1)
    (by norm_num)) (by positivity)

lemma log_floor {τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    1+|log (c*τ^((3:ℝ)/2))| ≤ (2+|log c|)*(1+|log τ|) := by
  rw [log_mul hc.ne' (by positivity),log_rpow hτ]
  have hb := abs_add_le (log c) ((3:ℝ)/2 * log τ)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)] at hb
  linarith only [hb,abs_nonneg (log τ),mul_nonneg (abs_nonneg (log c)) (abs_nonneg (log τ))]

theorem floor_holder (hg : IsGreen Γ K) (hx : Classical K φ X (Ico 0 T)) (hT : 0 < T)
    (hM : 0 < M) (hc : 0 < c)
    (hb : ∀ s ∈ Ico 0 T, ∀ q, ‖A X s q‖ ≤ M / (c*(T-s)^((3:ℝ)/2)) ∧
      c*(T-s)^((3:ℝ)/2) ≤ J X s q) :
    ∃ B : ℝ, exp 1 ≤ B ∧ ∀ s ∈ Ico 0 T, HolderBound (A X s) (1/24) B := by
  have hα : (1/24:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨C,hC,hf⟩ := force_holder hg hM hα
  refine deformation_holder_weighted hx.1 hT hα (by norm_num : (3:ℝ)/4 < 1)
    (k := C * (2+|log c|)*c^(-1-4*(1/24:ℝ))) (by positivity) ?_
  intro s hs H hH hh p q
  have hτ := sub_pos.mpr hs.2
  have hu := hf H _ hH (mul_pos hc (rpow_pos_of_pos hτ ((3:ℝ)/2))) _ (hx.1.2.1 _ hs).1
    (slice_smooth hx.1.2.2.1 hs) (hb s hs) hh
  have hp := (exp_pos _).trans_le hH
  have hl := zero_le_one.trans (show 1 ≤ log H by simpa only [log_exp] using log_le_log (exp_pos _) hH)
  refine (hu p q).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (td_nonneg p q) (1/24)))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_floor hc hτ)
    (show 0 ≤ C*H*log H by positivity)) (by positivity)).trans_eq ?_
  rw [mul_rpow hc.le (by positivity),← rpow_mul hτ.le,
    show (3:ℝ)/2 * (-1-4*(1/24)) = -1-3/4 by norm_num]
  ring

end ColdSheet.Three.Approx
