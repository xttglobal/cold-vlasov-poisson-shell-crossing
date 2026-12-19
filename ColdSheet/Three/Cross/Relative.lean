/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Term
import ColdSheet.Three.Sheet.InverseSquare

/-! # Relative acceleration on a time interval of close approach
The two copies of the ball count give a logarithm squared. The spatial
Lipschitz bound on velocity will recover one power of the logarithm. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (region cube_log)

variable {w : Window} {t D ε a b d C M : ℝ} {Y : Sheet} {p q : E}
  {K : Field} {Γ χ : Potential}

def cubeCost (D : ℝ) := 8*(2*D)*(2+(Real.log 2)⁻¹)^2

lemma cube_radii (hD : 0 < D) (hr : Regularity Y (w.interval t))
    (hc : BallCount Y (w.interval t) D) (he : ε ∈ Ioc (0:ℝ) 1)
    (p q : E) (hd : d ∈ Ioc (0:ℝ) 1) :
    let g := fun z => 1 / (d + radii Y ε p q z)^3
    Integrable g (winMeasure w t) ∧
    (∫ z, g z ∂winMeasure w t) ≤ cubeCost D * (1-Real.log d)^2 := by
  classical
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  let S := w.interval t ×ˢ (univ : Set E)
  let L := S.piecewise (radii Y ε p q) (fun _ => (1:ℝ))
  have hm : Measurable L := (radii_continuousOn hr ε p q).measurable_piecewise
    continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
  have hl (z) : L z ∈ Icc ε 1 := by
    by_cases hz : z ∈ S
    · rw [show L z = radii Y ε p q z from piecewise_eq_of_mem _ _ _ hz]
      exact radius_bounds he _ _ _ _
    · rw [show L z = 1 from piecewise_eq_of_notMem _ _ _ hz]
      exact ⟨he.2,le_rfl⟩
  have heq : L =ᵐ[winMeasure w t] radii Y ε p q :=
    (win_ae w t).mono fun z hz => piecewise_eq_of_mem _ _ _ (show z ∈ S from ⟨hz,mem_univ _⟩)
  let F := fun r : ℝ => 1 / (d+r)^3
  have he' := heq.fun_comp F
  have h0 (z) := he.1.trans_le (hl z).1
  have hi : Integrable (fun z => F (L z)) (winMeasure w t) := by
    refine Integrable.of_bound (measurable_const.div ((measurable_const.add hm).pow_const (3:ℕ))).aestronglyMeasurable (1 / d^3) (Eventually.of_forall fun z => ?_)
    have hp := hd.1
    have hz := h0 z
    unfold F
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ) < 1 / (d+L z)^3)]
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hp _)
      (pow_le_pow_left₀ hp.le (le_add_of_nonneg_right hz.le) _)
  refine ⟨hi.congr he', (integral_congr_ae he').symm.trans_le ?_⟩
  apply cube_log hm (fun z => (h0 z).le) (fun z => (hl z).2) (by positivity : 0 ≤ 2*D)
    hd hi (fun _ => le_rfl)
  intro j
  have hr' : region L j =ᵐ[winMeasure w t] region (radii Y ε p q) j := by
    filter_upwards [heq] with z hz
    exact congrArg (fun v => v ≤ scale j) hz
  rw [measureReal_congr hr']
  exact radii_count hD hc he.1 p q j

lemma relative_charge {r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    min 1 (d/r) / r^2 ≤ d * (graded 1 d r + 8 * (1 / (d+r)^3)) := by
  unfold graded
  rw [Real.rpow_one,mul_add]
  rcases le_total r d with h|h
  · have hs := (one_le_div hr).mpr h
    rw [min_eq_left hs,min_eq_left (((div_le_one hd).mpr h).trans hs),one_div]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_of_eq (by field_simp)
  · have hs := (div_le_one hr).mpr h
    rw [min_eq_right hs,min_eq_right (hs.trans ((one_le_div hd).mpr h))]
    apply le_add_of_nonneg_of_le (by positivity)
    have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ d+r) (add_le_add_left h r) 3
    rw [show d/r/r^2 = d*(8*(1/(r+r)^3)) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) h3) (by norm_num)) hd.le

def relativeField (G : Field) (Y : Sheet) (p q : E) (z : ℝ × E) :=
  G (Sheet.separation Y p z) - G (Sheet.separation Y q z)

lemma relative_continuous {G : Field} (hr : Regularity Y (w.interval t)) (hG : Continuous G)
    (p q : E) : Integrable (relativeField G Y p q) (winMeasure w t) := by
  have hi := ((hG.comp_continuousOn (Sheet.continuous_separation hr p)).sub
    (hG.comp_continuousOn (Sheet.continuous_separation hr q))).integrableOn_compact
      (μ := volume.prod dq) (isCompact_Icc.prod isCompact_cube)
  rw [show winMeasure w t = _ from Sheet.window_restrict (w.interval t)]
  exact hi

lemma relative_point {G : Field} (hC : 0 < C) (he : ε ∈ Ioc (0:ℝ) 1)
    (hd : 0 < d)
    (hK : ∀ x r, 0 < r → r ≤ ε + td x 0 → ∀ y, r ≤ ε + td y 0 →
      td x y ≤ M*d → ‖G x - G y‖ ≤ C * min 1 (d/r) / r^2)
    (z : ℝ × E) (h : td (Y.x z.1 p) (Y.x z.1 q) ≤ M*d) :
    let r := radii Y ε p q z
    ‖relativeField G Y p q z‖ ≤ C*d * (graded 1 d r + 8 * (1 / (d+r)^3)) := by
  intro r
  have hr : 0 < r := he.1.trans_le (radius_bounds he _ _ _ _).1
  obtain ⟨hx,hy⟩ := radius_le ε (Y.x z.1) p q z.2
  have hb := hK _ r hr hx _ hy (by rwa [td_sub_right])
  rw [mul_div_assoc] at hb
  rw [mul_assoc C]
  exact hb.trans (mul_le_mul_of_nonneg_left (relative_charge hd hr) hC.le)

end ColdSheet.Three.Geometry
