/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.PowerArithmetic
import ColdSheet.Three.Before.PowerDynamics
import ColdSheet.Three.Before.Stretch
import ColdSheet.Three.Density.TidalHolder

/-! # A linear Jacobian floor implies bounded deformation

A rough Hölder estimate at a single small exponent suffices. It gives
an integrable bound on the acceleration times the remaining time. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three
open BeforeTime
variable {K : Field} {Γ φ : Potential} {X : Sheet} {T M c a B : ℝ}

private lemma power_costs (hT : 0 < T) (hc : 0 < c) (hM : 0 < M)
    (ha : 0 < a) (hB : 0 < B) :
    ∃ k W : ℝ, 0 < W ∧ ∀ τ ∈ Ioc (0:ℝ) T, ∀ l : ℝ, 1 ≤ l →
      let U := B*(c*τ)⁻¹*(1+logScale a c τ l)
      U + B*a*M^((1:ℝ)/32)*M*τ^(-(817:ℝ)/256) ≤ k*l*τ^(-(16:ℝ)/5) ∧
      U*(M*τ^(-(3:ℝ)/8)) ≤ W*l*τ^(-(79:ℝ)/40) := by
  let A := B*c⁻¹*(logBudget a c*T^((3:ℝ)/5)+5)
  let E := B*a*M^((1:ℝ)/32)*M
  have hA : 0 < A := by unfold A logBudget; positivity
  have hE : 0 < E := by unfold E; positivity
  refine ⟨A*T^((8:ℝ)/5)+E*T^((11:ℝ)/1280),A*M,mul_pos hA hM,?_⟩
  intro τ hτ l hl U
  have hp := hτ.1
  have hl' := zero_lt_one.trans_le hl
  have hu : U ≤ A*l*τ^(-(8:ℝ)/5) := by
    refine (mul_le_mul_of_nonneg_left (log_scale_bound hp hτ.2 hl a c)
      (show 0 ≤ B*(c*τ)⁻¹ by positivity)).trans_eq ?_
    unfold A
    rw [show -(8:ℝ)/5 = -3/5-1 by norm_num,rpow_sub_one hp.ne',mul_inv_rev]
    ring
  constructor
  · have h₁ := compare_power hp hτ.2 (show -(16:ℝ)/5 ≤ -8/5 by norm_num)
    have h₂ := compare_power hp hτ.2 (show -(16:ℝ)/5 ≤ -817/256 by norm_num)
    norm_num at h₁ h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_pos hA hl').le
    have h₄ := mul_le_mul_of_nonneg_left h₂ hE.le
    have h₅ := mul_le_mul_of_nonneg_right hl
      (show 0 ≤ E*T^((11:ℝ)/1280)*τ^(-(16:ℝ)/5) by positivity)
    change U + E*_ ≤ _
    linarith only [hu,h₃,h₄,h₅]
  · refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
    rw [show -(79:ℝ)/40 = -(8:ℝ)/5 + -(3:ℝ)/8 by norm_num,rpow_add hp]
    ring

theorem bounded_deformation (hg : IsGreen Γ K) (hφ : Datum φ) (hT : 0 < T)
    (hX : Classical K φ X (Ico 0 T))
    (hj : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c*(T-t) ≤ J X t q) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Ico 0 T, ∀ q, ‖A X t q‖ ≤ M := by
  obtain ⟨c,hc,hj'⟩ := hj
  obtain ⟨M,hM,hm⟩ := stretch_bound hg hφ hX
  have hα : (1/32:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨B,hB,hest⟩ := Density.tidal_holder hg hα
  obtain ⟨C,hC,hC'⟩ := det_quadratic
  obtain ⟨D,hD,hD'⟩ := min_quadratic
  have ha := densityCost_pos hC hD hM hc (1/32)
  obtain ⟨k,W,hW,hkw⟩ := power_costs hT hc hM ha hB
  have hb (s) (hs : s ∈ Ico 0 T) (l : ℝ) (hl : 1 ≤ l)
      (hh : HolderBound (A X s) (1/32) (R T l s)) :
      HolderBound (accelDeriv K X s) (1/32) (k*l*(T-s)^(-(16:ℝ)/5)*R T l s) ∧
        ∀ p, ‖accelDeriv K X s p‖ ≤ W*l*(T-s)^(-(79:ℝ)/40) := by
    have hτ : T-s ∈ Ioc 0 T := ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1⟩
    have ht := hτ.1
    have hl' := zero_lt_one.trans_le hl
    have hms := mul_pos hM (rpow_pos_of_pos ht (-(3:ℝ)/8))
    have hlog := log_fit ht ha hc l
    rw [← cost_scale ht hc hD hM C] at hlog
    have hR : 0 < R T l s := exp_pos _
    obtain ⟨hd,hf⟩ := pull_tidal hg hα.1.le hB hest hC hD hms (mul_pos hc ht) hR.le
      (hD' _ hms) (hC' _ hms) (hX.1.2.1 s hs).1 (slice_smooth hX.1.2.2.1 hs)
      (hm s hs) (hj' s hs) hh (by unfold logScale; positivity) hlog
    rw [cost_scale ht hc hD hM C,cost_tangent ht hM] at hd
    obtain ⟨h₁,h₂⟩ := hkw _ hτ _ hl
    exact ⟨fun p q => (hd p q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ hR.le) (rpow_nonneg (td_nonneg _ _) _)),
      fun p => (hf p).trans h₂⟩
  obtain ⟨l,hl,hA⟩ := rough_holder hX.1 hT hα.2.le
    (fun s hs l hl hh => (hb s hs l hl hh).1)
  exact uniform_deformation hX.1 hT (mul_pos hW (zero_lt_one.trans_le hl)).le
    fun s hs => (hb s hs l hl (hA s hs)).2

end ColdSheet.Three
