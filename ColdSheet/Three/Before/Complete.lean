/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Start
import ColdSheet.Three.Before.FixedForce
import ColdSheet.Three.Before.Continuation
import ColdSheet.Three.Before.Layer
import ColdSheet.Three.Density.Material

/-! # Pre-crossing estimates from the rank condition

The loss of a small Hölder exponent pays for integrability in time.
The spatial divergence calculation uses a reconstruction of the symmetric
tensor from tangent derivatives and its trace in place of a layer cover. -/
noncomputable section
open Set MeasureTheory Real
open scoped ContDiff
namespace ColdSheet.Three
open BeforeTime
variable {Γ φ : Potential} {K : Field} {X : Sheet} {T : ℝ}

lemma bound_from_oscillation {G : Field} (hp : Periodic3 G) (hc : ContDiff ℝ ∞ G)
    {β B : ℝ} (hβ : 0 < β) (hB : 0 ≤ B) (hh : HolderBound (fderiv ℝ G) β B) (p : E) :
    ‖fderiv ℝ G p‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
  intro v hv
  have hi : Integrable (fun q => fderiv ℝ G q v) dq :=
    integrable_dq_cont ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
  have he : fderiv ℝ G p v = ∫ q, fderiv ℝ G p v - fderiv ℝ G q v ∂dq := by
    rw [integral_sub (integrable_const _) hi,vector_mean hp hc,sub_zero]
    simp
  rw [he]
  refine le_trans (norm_integral_le_of_norm_le (integrable_const (μ := dq) B) ?_) (by simp)
  exact Filter.Eventually.of_forall fun q => by
    have h := (fderiv ℝ G p-fderiv ℝ G q).le_of_opNorm_le (hh p q) v
    rw [hv,mul_one] at h
    exact h.trans (mul_le_of_le_one_right hB (rpow_le_one (td_nonneg _ _) (td_le_one _ _) hβ.le))

theorem inputs_from_classical (hg : IsGreen Γ K) (hφ : InG K φ)
    (hT : 0 < T) (hX : Classical K φ X (Ico 0 T)) :
    Classical K φ (closeSheet K X) (Ico 0 T) ∧ Inputs (closeSheet K X) T := by
  have hj := jacobian_lower hg hφ hX hT
  obtain ⟨M,hM,hm⟩ := bounded_deformation hg hφ.1 hT hX hj
  obtain ⟨m,hm',hr⟩ := all_rank_margin hφ hX hm
  refine close_inputs hg hX hT hj ?_
  obtain ⟨c,hc,hj'⟩ := hj
  intro β hβ
  obtain ⟨a,hba,ha⟩ := exists_between hβ.2
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨hβ.1.trans hba,ha⟩
  obtain ⟨B,hB,hh⟩ := Density.uniform_holder hg hX hT ha' hM hc
    (fun s hs q => ⟨hm s hs q,hj' s hs q⟩)
  obtain ⟨V,W,hV,hW,hf⟩ := integrable_force hg hc hβ.1 hba ha hM hm' ((exp_pos _).trans_le hB)
  let w := fun t => V*(T-t)^((a-β)/6-1)+W
  have hw (t) (ht : t ∈ Ico 0 T) : HolderBound (fderiv ℝ (F K (X.x t))) β (w t) :=
    hf _ (sub_pos.mpr ht.2) _ (hX.1.2.1 t ht).1 (slice_smooth hX.1.2.2.1 ht)
      (hm t ht) (hr t ht) (hj' t ht) (hh t ht)
  refine ⟨w,?_,?_,hw⟩
  · exact ((time_power hT (a := (a-β)/6-1) (by linarith)).const_mul V).add
      (integrableOn_const measure_Ico_lt_top.ne)
  · intro t ht q
    have hτ := sub_pos.mpr ht.2
    have hs := slice_smooth (f := fun s => F K (X.x s)) hX.1.smooth_force ht
    exact bound_from_oscillation (force_periodic hg (hX.1.2.1 t ht).1
      (slice_smooth hX.1.2.2.1 ht) (hX.2 t ht)) hs hβ.1 (by unfold w; positivity) (hw t ht) q

theorem before_of_existence (hg : IsGreen Γ K)
    -- Supplied by classicalStart in before_crossing below.
    (hex : ∀ φ, Datum φ → (times K φ).Nonempty) : Before K := by
  intro φ hφ
  obtain ⟨hT,X,hX⟩ := maximal_classical (hex φ hφ.1)
    (boundedTimes hg hφ.1) (classicalAgreement hg)
  exact ⟨_,inputs_from_classical hg hφ hT hX⟩

theorem before_crossing (hg : IsGreen Γ K) : Before K :=
  before_of_existence hg (classicalStart hg)

end ColdSheet.Three
