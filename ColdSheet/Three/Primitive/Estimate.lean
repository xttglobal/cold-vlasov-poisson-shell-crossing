/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Primitive.Compact
import ColdSheet.Three.Primitive.Slice
import ColdSheet.Three.Primitive.Integrate

/-! # A single logarithm for the signed tidal tensor on the constant function -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Weak
open Geometry

variable {Γ φ χ : Potential} {K : Field} {X : Sheet} {T D : ℝ}

lemma hard_integrable (hg : IsGreen Γ K) {Y : Field} (hy : Continuous Y)
    {r : ℝ} (hr : 0 < r) (p : E) :
    Integrable (fun u => hard K r (Y p-Y u)) dq := by
  obtain ⟨C,_,hc⟩ := hard_size hg
  exact Integrable.of_bound (measurable_hard K
    (measurable_const.sub hy.measurable) measurable_const).aestronglyMeasurable
    (C/r^3) (Eventually.of_forall fun _ => hc r hr _)

theorem observation_log (hg : IsGreen Γ K) (hχ : Mollifier χ) (hT : 0 < T)
    (hx : RegularSheet K φ X T) (hD : 0 < D) (hc : BallCount X (Icc 0 T) D)
    (hj : ∀ s ∈ Icc 0 T, ∀ p, Geometry.jac (A X s p) = 0 →
      fderiv ℝ Geometry.jac (A X s p) ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ r ∈ Ioo (0:ℝ) (1/4), ∀ p : E,
      (∫ s in Icc 0 T, ‖∫ u, hard K r (X.x s p-X.x s u) ∂dq‖) ≤ A * (1-Real.log r) := by
  obtain ⟨M,N,hM,hN,hm⟩ := all_recover hx.2.1 hj
  obtain ⟨β,Q,hβ,hβ',hQ,hq⟩ := all_holder hx
  obtain ⟨C,hC,hk⟩ := kernel_diff hg.2.1 (softBounds hg hχ) hM.le
  obtain ⟨H,hH,hh⟩ := hard_bound hg hχ
  obtain ⟨B,hB,hb⟩ := bump_bound hχ
  obtain ⟨F,hF,hf⟩ := graded_full hD one_pos le_rfl hx.2.1 hc
  obtain ⟨G,hG,hg'⟩ := graded_full hD hβ (hβ'.trans (by norm_num)) hx.2.1 hc
  let S := H+16*B*N
  let R := tanCost M (C*(1+M)) N Q
  have hS : 0 < S := by unfold S; positivity
  have hR : 0 < R := tanCost_pos hM.le (by positivity) hN hQ
  refine ⟨T*N+S*F+R*G,by positivity,?_⟩
  intro r hr p
  have he : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le.trans (by norm_num)⟩
  obtain ⟨hgi,hgb⟩ := hf r he p r he
  obtain ⟨hhi,hhb⟩ := hg' r he p 1 ⟨one_pos,le_rfl⟩
  let U := fun s => ∫ u, hard K r (X.x s p-X.x s u) ∂dq
  refine (observation_time (U := U) (N := N) (S := S) (R := R) hT.le hgi hhi ?_).trans ?_
  · intro s hs hi
    obtain ⟨hy,hy'⟩ := hq s hs
    obtain ⟨ha,hn,hv⟩ := hm s hs
    let V := fun u => tangent (A X s u) (row (softened K χ r) (X.x s) p u)
    have hρ (u) : 0 < radii X r p p (s,u) := hr.1.trans_le (radius_bounds he _ _ _ _).1
    have hg0 : 0 ≤ ∫ u, graded 1 r (radii X r p p (s,u)) ∂dq :=
      integral_nonneg fun u => graded_nonneg _ hr.1 (hρ u)
    have hh0 : 0 ≤ ∫ u, graded β 1 (radii X r p p (s,u)) ∂dq :=
      integral_nonneg fun u => graded_nonneg _ one_pos (hρ u)
    refine integral_observation (V := V) hi (hard_integrable hg hy.continuous hr.1 p)
      (by positivity) ?_ ?_
    · exact fun u => observation_residual hg hχ hr hN hH hB (hh r he) (hb r hr.1) p u
        (hj s hs u) (hn u)
    · exact observation_tangent (((softBounds hg hχ).1 r hr.1).of_le (by simp))
        (softened_periodic hg.2.1 χ r) he hM hN hC hβ hβ' hQ (hx.2.1.1 s hs).1 hy hy'
        ha (hj s hs) hn hv (fun x a hp hu => ⟨(hk r he x a hp hu).1,(hk r he x a hp hu).2.1⟩) p
  · rw [Real.log_one,sub_zero,mul_one] at hhb
    have hle : 1 ≤ 1 - Real.log r := by linarith only [Real.log_nonpos he.1.le he.2]
    refine (add_le_add (add_le_add (le_mul_of_one_le_right (by positivity : 0 ≤ T*N) hle)
      (mul_le_mul_of_nonneg_left hgb hS.le)) ((mul_le_mul_of_nonneg_left hhb hR.le).trans
      (le_mul_of_one_le_right (by positivity) hle))).trans_eq ?_
    ring

end ColdSheet.Three.Weak
