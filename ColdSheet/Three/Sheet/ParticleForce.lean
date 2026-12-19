/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Cells
import ColdSheet.Three.Sheet.ParticleODE
import ColdSheet.Three.Geometry.Distance

/-! # Comparison with a softened force at fixed label
Take the label integral before the time integral. In particular the bound
uses a single fixed centre trajectory throughout. -/
noncomputable section
open Set MeasureTheory Filter
open ColdSheet.Three.Geometry
namespace ColdSheet.Three.Sheet

variable {n : ℕ} {K : Field} {χ φ : Potential} {Y : Sheet} {ε C D t T : ℝ}

def row (ε : ℝ) (Y : Sheet) (q : E) (s : ℝ) :=
  ∫ p, ((ε + td (Y.x s q) (Y.x s p))^3)⁻¹ ∂dq

private lemma row_dom (he : 0 < ε) (x y : E) :
    ‖((ε + td x y)^3)⁻¹‖ ≤ (ε^3)⁻¹ := by
  have hp := td_nonneg x y
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ he.le (le_add_of_nonneg_right hp) 3)

private lemma row_cont (he : 0 < ε) (Y : Field) (hY : Continuous Y) (q : E) :
    Continuous (fun p => ((ε + td (Y q) (Y p))^3)⁻¹) := by
  refine ((continuous_const.add
    (continuous_td.comp (continuous_const.prodMk hY))).pow 3).inv₀ ?_
  intro p
  exact (pow_pos (add_pos_of_pos_of_nonneg he (td_nonneg (Y q) (Y p))) 3).ne'

lemma row_integrable (he : 0 < ε) (Y : Field) (hY : Continuous Y) (q : E) :
    Integrable (fun p => ((ε + td (Y q) (Y p))^3)⁻¹) dq :=
  (integrable_const ((ε^3)⁻¹)).mono' (row_cont he Y hY q).aestronglyMeasurable
    (Eventually.of_forall fun _ => row_dom he _ _)

lemma row_nonneg (he : 0 < ε) (Y : Sheet) (q : E) (s : ℝ) : 0 ≤ row ε Y q s :=
  integral_nonneg fun _ => inv_nonneg.mpr (pow_nonneg (add_nonneg he.le (td_nonneg _ _)) _)

lemma soft_slice (hY : SoftSheet K χ ε φ Y T) (ht : t ∈ Icc 0 T) :
    Continuous (Y.x t) :=
  hY.2.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,mem_univ _⟩)

lemma row_continuousOn (he : 0 < ε) (hY : SoftSheet K χ ε φ Y T) (q : E) :
    ContinuousOn (row ε Y q) (Icc 0 T) := by
  unfold row
  apply continuousOn_of_dominated (bound := fun _ => (ε^3)⁻¹)
  · exact fun s hs => (row_cont he _ (soft_slice hY hs) q).aestronglyMeasurable
  · exact fun _ _ => Eventually.of_forall fun _ => row_dom he _ _
  · exact integrable_const _
  · have hf (p : E) : ContinuousOn (fun s => Y.x s p) (Icc 0 T) :=
      fun s hs => ((hY.2.1 s hs).2.2 p).continuousWithinAt
    refine Eventually.of_forall fun p => ContinuousOn.inv₀
      ((continuousOn_const.add
        (continuous_td.comp_continuousOn ((hf q).prodMk (hf p)))).pow 3) ?_
    intro s _
    exact (pow_pos (add_pos_of_pos_of_nonneg he (td_nonneg (Y.x s q) (Y.x s p))) 3).ne'

private lemma cube_bound {x w : E} (he : 0 < ε) (hC : 0 ≤ C)
    (hw : w ∈ Metric.closedBall x (ε/2)) :
    C / (ε + td w 0)^3 ≤ 8*C / (ε + td x 0)^3 := by
  have h₁ := td_nonneg w 0
  have h₂ := td_nonneg x 0
  have hdist := td_le_norm_sub x w
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hw
  have h : ε + td x 0 ≤ 2 * (ε + td w 0) := by
    linarith [td_triangle x w 0]
  have hp := pow_le_pow_left₀ (add_nonneg he.le h₂) h 3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp hC).trans_eq (by ring)

lemma kernel_change (he : 0 < ε) (hC : 0 ≤ C) (hd : Differentiable ℝ K)
    (hb : ∀ w, ‖fderiv ℝ K w‖ ≤ C / (ε + td w 0)^3)
    (hsmall : D ≤ ε/4) {x z : E} (hx : ‖z-x‖ ≤ 2*D) :
    ‖K z - K x‖ ≤ (16*C*D) * ((ε + td x 0)^3)⁻¹ := by
  have hz : z ∈ Metric.closedBall x (ε/2) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith
  have hc := (convex_closedBall x (ε/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hd w) (fun w hw => (hb w).trans (cube_bound he hC hw))
    (Metric.mem_closedBall_self (by positivity)) hz
  have ht := td_nonneg x 0
  exact hc.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by
    rw [div_eq_mul_inv]
    ring))

lemma force_change (hn : 0 < n) (he : 0 < ε) (hC : 0 ≤ C) (hd : Differentiable ℝ K)
    (hb : ∀ w, ‖fderiv ℝ K w‖ ≤ C / (ε + td w 0)^3)
    (hsmall : D ≤ ε/4) (x : Index n → E) (hY : Continuous (Y.x t))
    (hx : ∀ p ∈ unitCell, ‖x (cell hn p) - Y.x t p‖ ≤ D) (q : E) (hq : q ∈ unitCell)
    (hi : Absolute K (Y.x t) q) :
    ‖accel K x (cell hn q) - F K (Y.x t) q‖ ≤ (16*C*D) * row ε Y q t := by
  let f := fun j => K (x (cell hn q) - x j)
  have hfi : Integrable (fun p => f (cell hn p)) dq :=
    (Integrable.of_finite (f := f)).comp_measurable (measurable_cell hn)
  rw [accel,← cell_integral hn f,F,← integral_sub hfi hi,row,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((row_integrable he _ hY q).const_mul _)
  filter_upwards [ae_unitCell] with p hp
  have hdist : td (Y.x t q) (Y.x t p) = td (Y.x t q - Y.x t p) 0 := by
    rw [← norm_wrap,← norm_wrap,sub_zero]
  rw [hdist]
  apply kernel_change he hC hd hb hsmall
  rw [sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hx q hq) (hx p hp))

end ColdSheet.Three.Sheet
