/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.BumpProfile

/-! # Isolating the displacement of a contact away from the observation
Both close observation values and the change of the value on distant
sources cost only the logarithmic modulus.
-/
noncomputable section
open MeasureTheory Set Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {Γ χ : Potential} {X Y : Sheet} {U : ℝ → Field} {w : Window}
  {f : ℝ → ℝ} {t ε b B B' R β d : ℝ} {p q : E}

def far (p q : E) := {z : ℝ × E | 2*td p q < td z.2 p}

def shiftTerm (χ : Potential) (ε : ℝ) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ)
    (p q : E) (z : ℝ × E) :=
  (far p q).indicator (fun z => (bumpValue χ ε Y p z - bumpValue χ ε Y q z) •
    meanTerm Y U f p z) z

def shiftForce (χ : Potential) (ε : ℝ) (Y : Sheet) (U : ℝ → Field) (w : Window)
    (t : ℝ) (f : ℝ → ℝ) (p q : E) :=
  ∫ z, shiftTerm χ ε Y U f p q z ∂winMeasure w t

lemma bumpValue_integrable (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (hy : MapClass X Y w t) (q : E) :
    Integrable (bumpValue χ ε Y q) (winMeasure w t) := by
  let S := w.interval t ×ˢ cube
  have hY := regularity_continuousOn_x hy.2.1
  have hsub : S ⊆ w.interval t ×ˢ (univ : Set E) := prod_mono_right (subset_univ _)
  have hmap : MapsTo (fun z : ℝ × E => (z.1,q)) S (w.interval t ×ˢ univ) :=
    fun z hz => ⟨hz.1,mem_univ _⟩
  have hc : ContinuousOn (fun z : ℝ × E => (z.1,q)) S :=
    (continuous_fst.prodMk continuous_const).continuousOn
  have hv : ContinuousOn (bumpValue χ ε Y q) S :=
    (bump_smooth hχ hε).continuous.comp_continuousOn ((hY.comp hc hmap).sub (hY.mono hsub))
  have hh : IntegrableOn (bumpValue χ ε Y q) S (volume.prod dq) :=
    hv.integrableOn_compact (isCompact_Icc.prod isCompact_cube)
  unfold IntegrableOn S at hh
  rwa [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem ae_mem_cube] at hh

lemma shift_integrable (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B')
    (hR : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (p q : E) :
    Integrable (shiftTerm χ ε Y U f p q) (winMeasure w t) := by
  have hb := bumpValue_integrable hχ hε h.2.2.2.2.1
  obtain ⟨A,_,ha⟩ := bump_bound hχ
  have hdiff := (hb p).sub (hb q)
  have hf : MeasurableSet (far p q) := measurableSet_lt measurable_const (source_dist_cont p).measurable
  refine ((mean_integrable h hR p).bdd_smul (A/ε^3+A/ε^3) hdiff.aestronglyMeasurable ?_).indicator hf
  refine Eventually.of_forall fun z => ?_
  rw [Pi.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [Real.norm_eq_abs] <;>
    exact (ha ε hε.1 _ _).1

lemma near_term (h : LinearData K χ X Y U w f t ε b B B')
    (hR0 : 0 ≤ R) (hr : ∀ s ∈ w.interval t, ∀ u, ‖recover (A Y s u)‖ ≤ R)
    (hb : 0 < β) (hmin : β ≤ w.aMin) (hd : d ∈ Ioc (0:ℝ) 1)
    {z : ℝ × E} (hz : z.1 ∈ w.interval t) (hnear : td z.2 p ≤ 3*d) :
    ‖bumpTerm χ ε Y U f p z‖ ≤
      3*R*B*powerWeight w t f d * profile β d χ ε Y p z := by
  have hB := h.2.2.1
  have hy := h.2.2.2.2.1
  have ha := (hy.2.2.2.2.2.2 z.1 hz).1
  have hgain := small_capped hb hd.1 (hmin.trans ha.1)
    (ha.2.trans (hy.2.2.2.2.1.le.trans (by norm_num))) (td_nonneg _ _) hnear
  have hU := (h.2.2.2.2.2.2.2.1 z.1 hz).1 p z.2
  rw [td_comm] at hU
  have hu := hU.trans (mul_le_mul_of_nonneg_left hgain hB)
  have hc := contact_norm (hr z.1 hz z.2)
  have hval := ((contact _).le_of_opNorm_le hc _).trans (mul_le_mul_of_nonneg_left hu hR0)
  have hg := capped_nonneg β hd.1 (td_nonneg z.2 p)
  change ‖bumpValue χ ε Y p z • meanTerm Y U f p z‖ ≤ _
  rw [meanTerm,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hval (abs_nonneg _))
    (abs_nonneg _)).trans ?_
  unfold profile
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_bound h hd.1.le hd.2 hz) (by positivity : 0 ≤ 3*R*B))
    (mul_nonneg (abs_nonneg _) hg))
  exact le_of_eq (by ring)

lemma profile_nonneg (hd : 0 < d) (χ ε Y p z) :
    0 ≤ profile β d χ ε Y p z :=
  mul_nonneg (abs_nonneg _) (capped_nonneg β hd (td_nonneg _ _))

lemma shift_error (h : LinearData K χ X Y U w f t ε b B B')
    (hR0 : 0 ≤ R) (hr : ∀ s ∈ w.interval t, ∀ u, ‖recover (A Y s u)‖ ≤ R)
    (hb : 0 < β) (hmin : β ≤ w.aMin) (hd : 0 < td p q)
    {z : ℝ × E} (hz : z.1 ∈ w.interval t) :
    ‖bumpTerm χ ε Y U f p z - bumpTerm χ ε Y U f q z - shiftTerm χ ε Y U f p q z‖ ≤
      3*R*B*powerWeight w t f (td p q) *
        (profile β (td p q) χ ε Y p z + profile β (td p q) χ ε Y q z) := by
  have hd' : td p q ∈ Ioc (0:ℝ) 1 := ⟨hd,td_le_one p q⟩
  by_cases hfar : z ∈ far p q
  · have hB := h.2.2.1
    have hP := powerWeight_nonneg w t f hd.le
    have hp := profile_nonneg (β := β) hd χ ε Y p z
    have hq : td p q ≤ td z.2 q := by
      have htri := td_triangle z.2 q p
      rw [td_comm q p] at htri
      change 2*td p q < td z.2 p at hfar
      linarith only [hfar,htri]
    have he : bumpTerm χ ε Y U f p z - bumpTerm χ ε Y U f q z - shiftTerm χ ε Y U f p q z =
        bumpValue χ ε Y q z • (meanTerm Y U f p z - meanTerm Y U f q z) := by
      rw [shiftTerm,indicator_of_mem hfar,sub_smul,smul_sub]
      change bumpValue χ ε Y p z • meanTerm Y U f p z - bumpValue χ ε Y q z • meanTerm Y U f q z -
        (_ - _) = _
      abel
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp)
      (by positivity : 0 ≤ 3*R*B*powerWeight w t f (td p q)))
    have hmc : capped β (td p q) (td z.2 q) = 1 :=
      min_eq_left (Real.one_le_rpow ((one_le_div hd).mpr hq) hb.le)
    simp only [profile,hmc,mul_one,meanTerm,← smul_sub,← map_sub,
      sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]
    have hc := contact_norm (hr z.1 hz z.2)
    have hu := (h.2.2.2.2.2.2.2.1 z.1 hz).1 p q
    have hv := ((contact _).le_of_opNorm_le hc _).trans (mul_le_mul_of_nonneg_left hu hR0)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
      (abs_nonneg _)).trans ?_
    rw [mul_comm _ |bumpValue χ ε Y q z|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← mul_assoc R,mul_left_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hR0 (by norm_num)) hB)
      (weight_bound h hd.le hd'.2 hz) (by positivity) (by positivity)
  · rw [shiftTerm,indicator_of_notMem hfar,sub_zero,mul_add]
    have hnear : td z.2 p ≤ 2*td p q := le_of_not_gt hfar
    exact (norm_sub_le _ _).trans (add_le_add
      (near_term h hR0 hr hb hmin hd' hz (by linarith only [hnear,hd]))
      (near_term h hR0 hr hb hmin hd' hz (by linarith only [hnear,td_triangle z.2 p q])))

end ColdSheet.Three.Geometry
