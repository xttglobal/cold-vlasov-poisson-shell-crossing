/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Shift

/-! Endpoint majorant in the original time and label variables. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {χ : Potential} {K : Field} {X Y : Sheet} {w : Window}
  {t ε b B B' : ℝ} {U : ℝ → Field} {f : ℝ → ℝ}

def edgeRegion (w : Window) (t : ℝ) (q : E) (d M : ℝ) :=
  {z : ℝ × E | min (z.1 - w.start) (t - z.1) * td z.2 q ≤ M*d}

def edgeTerm (χ : Potential) (ε : ℝ) (Y : Sheet) (w : Window) (t : ℝ)
    (f : ℝ → ℝ) (q : E) (d M : ℝ) (z : ℝ × E) :=
  (edgeRegion w t q d M).indicator
    (fun z => |bumpValue χ ε Y q z| * |f z.1| * (td z.2 q) ^ w.α t) z

lemma edge_nonneg (χ : Potential) (ε : ℝ) (Y : Sheet) (w : Window) (t : ℝ)
    (f : ℝ → ℝ) (q : E) (d M : ℝ) (z : ℝ × E) :
    0 ≤ edgeTerm χ ε Y w t f q d M z :=
  indicator_nonneg (fun z _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (Real.rpow_nonneg (td_nonneg _ _) _)) z

lemma edgeRegion_meas (w : Window) (t : ℝ) (q : E) (d M : ℝ) :
    MeasurableSet (edgeRegion w t q d M) :=
  measurableSet_le ((((measurable_fst.sub measurable_const).min
    (measurable_const.sub measurable_fst))).mul (source_dist_cont q).measurable)
    measurable_const

lemma edge_integrable (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B') (q : E) (d M : ℝ) :
    Integrable (edgeTerm χ ε Y w t f q d M) (winMeasure w t) := by
  obtain ⟨_,_,_,_,hy,_,_,_,hf,_,_⟩ := h
  let S := w.interval t ×ˢ cube
  have hY := regularity_continuousOn_x hy.2.1
  have hsub : S ⊆ w.interval t ×ˢ (univ : Set E) := prod_mono_right (subset_univ _)
  have hmap : MapsTo (fun z : ℝ × E => (z.1,q)) S (w.interval t ×ˢ univ) :=
    fun z hz => ⟨hz.1,mem_univ _⟩
  have hc : Continuous (fun z : ℝ × E => (z.1,q)) := continuous_fst.prodMk continuous_const
  have hv : ContinuousOn (bumpValue χ ε Y q) S :=
    (bump_smooth hχ hε).continuous.comp_continuousOn
      ((hY.comp hc.continuousOn hmap).sub (hY.mono hsub))
  have hf' : ContinuousOn (fun z : ℝ × E => f z.1) S :=
    hf.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have ha : 0 ≤ w.α t :=
    hy.2.2.2.1.le.trans (hy.2.2.2.2.2.2 t (right_mem_Icc.mpr hy.1.1)).1.1
  have hr : Continuous (fun z : ℝ × E => td z.2 q ^ w.α t) :=
    (source_dist_cont q).rpow_const (fun _ => Or.inr ha)
  have hh := ((hv.abs.mul hf'.abs).mul hr.continuousOn).integrableOn_compact
    (μ := volume.prod dq) (isCompact_Icc.prod isCompact_cube)
  unfold IntegrableOn at hh
  rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem ae_mem_cube] at hh
  exact hh.indicator (edgeRegion_meas _ _ _ _ _)

end ColdSheet.Three.Geometry
