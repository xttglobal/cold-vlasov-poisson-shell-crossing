/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.CappedIntegral
import ColdSheet.Three.Geometry.ContactCount
import ColdSheet.Three.Geometry.Contact

/-! # A logarithmic estimate for the mollifier with a capped weight
The logarithm depends only on observation scale, uniformly down to
zero softening. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Geometry

variable {X Y : Sheet} {K : Field} {χ φ : Potential} {w : Window} {β d τ ε t : ℝ}

def bumpValue (χ : Potential) (ε : ℝ) (Y : Sheet) (q : E) (z : ℝ × E) :=
  bump χ ε (Y.x z.1 q-Y.x z.1 z.2)

def profile (β d : ℝ) (χ : Potential) (ε : ℝ) (Y : Sheet) (q : E) (z : ℝ × E) :=
  |bumpValue χ ε Y q z| * capped β d (td z.2 q)

lemma source_dist_cont (q : E) : Continuous (fun z : ℝ × E => td z.2 q) := by
  have h := continuous_td.comp ((show Continuous (fun z : ℝ × E => z.2) from continuous_snd).prodMk (continuous_const (y := q)))
  exact h

lemma profile_integrable (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (hb : 0 < β) (hy : MapClass X Y w t) (q : E) (d : ℝ) :
    Integrable (profile β d χ ε Y q) (winMeasure w t) := by
  let S := w.interval t ×ˢ cube
  have hY := regularity_continuousOn_x hy.2.1
  have hsub : S ⊆ w.interval t ×ˢ (univ : Set E) := prod_mono_right (subset_univ _)
  have hmap : MapsTo (fun z : ℝ × E => (z.1,q)) S (w.interval t ×ˢ univ) :=
    fun z hz => ⟨hz.1,mem_univ _⟩
  have hc : ContinuousOn (fun z : ℝ × E => (z.1,q)) S :=
    (continuous_fst.prodMk continuous_const).continuousOn
  have hy' := (hY.comp hc hmap).sub (hY.mono hsub)
  have hv : ContinuousOn (bumpValue χ ε Y q) S :=
    (bump_smooth hχ hε).continuous.comp_continuousOn hy'
  have hr : Continuous (fun z : ℝ × E => capped β d (td z.2 q)) :=
    continuous_const.min (((source_dist_cont q).div_const d).rpow_const (fun _ => Or.inr hb.le))
  have ht : ContinuousOn (profile β d χ ε Y q) S := hv.abs.mul hr.continuousOn
  have hh : IntegrableOn (profile β d χ ε Y q) S (volume.prod dq) :=
    ht.integrableOn_compact (isCompact_Icc.prod isCompact_cube)
  unfold IntegrableOn S at hh
  rwa [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem ae_mem_cube] at hh

theorem profile_bound (hχ : Mollifier χ) (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ))
    (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (w : Window) (Y : Sheet) (t : ℝ),
      w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 → MapClass X Y w t →
      ∀ ε ∈ Ioo (0:ℝ) (1/4), ∀ d ∈ Ioc (0:ℝ) 1, ∀ q,
      (∫ z, profile β d χ ε Y q z ∂winMeasure w t) ≤ C*(1-Real.log d) := by
  obtain ⟨δ,D,hδ,hD,hcount⟩ := source_count hτ hc hi
  obtain ⟨A,hA,hbound⟩ := bump_bound hχ
  refine ⟨δ,hδ,?_⟩
  intro β hb
  obtain ⟨H,hH,hcap⟩ := capped_sum hb
  refine ⟨D*A*H,by positivity,?_⟩
  intro w Y t hw hη hsm hlen hy ε hε d hd q
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  obtain ⟨hball,hshell⟩ := hcount w Y t hw hη hsm hlen hy ε hε.1 q
  have hprof := profile_integrable hχ hε hb hy q d
  have hv : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  obtain ⟨m,hm⟩ := (hv.eventually (gt_mem_nhds hε.1)).exists
  rw [mul_assoc (D*A)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcap d hd m) (mul_nonneg hD.le hA.le))
  refine capped_integral hb hd.1 hD.le hA.le hε.1 hprof (source_dist_cont q).measurable
    (fun z => ⟨td_nonneg _ _,td_le_one _ _⟩) ?_ ?_ ?_ m hm.le
  · intro z
    exact mul_le_mul_of_nonneg_right (hbound ε hε.1 _ _).1 (capped_nonneg _ hd.1 (td_nonneg _ _))
  · exact ⟨_,hball,(win_ae w t).mono fun z hz h => ⟨hz,h⟩⟩
  · intro r hr
    refine ⟨_,hshell _ hr,?_⟩
    filter_upwards [win_ae w t] with z hz hmem hne
    refine ⟨⟨hz,(hbound ε hε.1 _ _).2 ?_⟩,hmem⟩
    intro hzero
    exact hne (by simp only [profile,bumpValue,hzero,abs_zero,zero_mul])

end ColdSheet.Three.Geometry
