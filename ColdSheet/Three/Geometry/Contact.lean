/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.SoftTensor
import ColdSheet.Three.Geometry.TangentEstimate

/-! # The contact term and its smooth background -/
noncomputable section
open MeasureTheory Set Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {Γ χ : Potential} {X Y : Sheet} {U : ℝ → Field} {w : Window}
  {f : ℝ → ℝ} {t ε b B B' R : ℝ}

def meanTerm (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (q : E) (z : ℝ × E) :=
  f z.1 • contact (A Y z.1 z.2) (U z.1 q - U z.1 z.2)

def bumpTerm (χ : Potential) (ε : ℝ) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ)
    (q : E) (z : ℝ × E) :=
  bump χ ε (Y.x z.1 q - Y.x z.1 z.2) • meanTerm Y U f q z

def meanForce (Y : Sheet) (U : ℝ → Field) (w : Window) (t : ℝ) (f : ℝ → ℝ) (q : E) :=
  ∫ z, meanTerm Y U f q z ∂winMeasure w t

def bumpForce (χ : Potential) (ε : ℝ) (Y : Sheet) (U : ℝ → Field) (w : Window)
    (t : ℝ) (f : ℝ → ℝ) (q : E) :=
  ∫ z, bumpTerm χ ε Y U f q z ∂winMeasure w t

lemma win_ae (w : Window) (t : ℝ) : ∀ᵐ z ∂winMeasure w t, z.1 ∈ w.interval t :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

lemma mean_integrable (h : LinearData K χ X Y U w f t ε b B B')
    (hR : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (p : E) : Integrable (meanTerm Y U f p) (winMeasure w t) := by
  obtain ⟨_,_,_,_,hy,_,hu,_,hf,_,_⟩ := h
  let S := w.interval t ×ˢ cube
  have hsub : S ⊆ w.interval t ×ˢ (univ : Set E) := prod_mono_right (subset_univ _)
  have hmap : MapsTo (fun z : ℝ × E => (z.1,p)) S (w.interval t ×ˢ univ) :=
    fun z hz => ⟨hz.1,mem_univ _⟩
  have hc : ContinuousOn (fun z : ℝ × E => (z.1,p)) S :=
    (continuous_fst.prodMk continuous_const).continuousOn
  have hu' := (hu.comp hc hmap).sub (hu.mono hsub)
  have hf' : ContinuousOn (fun z : ℝ × E => f z.1) S :=
    hf.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hL := hy.2.1.2.2.1.mono hsub
  have hr : ContinuousOn (fun z : ℝ × E => recover (A Y z.1 z.2)) S := by
    intro z hz
    have hrec : ContinuousAt recover (Function.uncurry (A Y) z) :=
      (recover_smooth (hR z.1 hz.1 z.2)).continuousAt
    exact hrec.comp_continuousWithinAt (hL z hz)
  have ht : ContinuousOn (meanTerm Y U f p) S :=
    hf'.smul ((hr.clm_apply continuousOn_const).clm_apply hu')
  have hh : IntegrableOn (meanTerm Y U f p) S (volume.prod dq) :=
    ht.integrableOn_compact (isCompact_Icc.prod isCompact_cube)
  unfold IntegrableOn S at hh
  rwa [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem ae_mem_cube] at hh

lemma force_split (hg : IsGreen Γ K) (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B')
    (hR : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (p : E) :
    let G := softened K χ ε
    Integrable (bumpTerm χ ε Y U f p) (winMeasure w t) ∧
    linearForce G Y U w t f p = tanForce G Y U w t f p +
      meanForce Y U w t f p - bumpForce χ ε Y U w t f p := by
  let G := softened K χ ε
  have hk : ContDiff ℝ 1 G := ((softBounds hg hχ).1 ε hε.1).of_le (by simp)
  have hd := hk.continuous_fderiv one_ne_zero
  have ht := tan_integrable h hk hR p
  have hl := term_integrable h hd p
  have hm := mean_integrable h hR p
  have he : (fun z => tanTerm G Y U f p z + meanTerm Y U f p z -
      linearTerm (fderiv ℝ G) Y U f p z) =ᵐ[winMeasure w t] bumpTerm χ ε Y U f p := by
    filter_upwards [win_ae w t] with z hz
    let L := A Y z.1 z.2
    let x := Y.x z.1 p - Y.x z.1 z.2
    let v := U z.1 p - U z.1 z.2
    have hd' : fderiv ℝ G x = tangent L ((fderiv ℝ G x).comp L) +
        (1-bump χ ε x) • contact L := soft_tensor hg hχ hε (hR _ hz _) x
    change f z.1 • tangent L ((fderiv ℝ G x).comp L) v + f z.1 • contact L v -
        f z.1 • fderiv ℝ G x v = bump χ ε x • (f z.1 • contact L v)
    conv_lhs => rhs; rw [hd',add_apply,smul_apply,sub_smul,one_smul,smul_add,smul_sub,
      smul_comm (f z.1) (bump χ ε x)]
    abel
  refine ⟨((ht.add hm).sub hl).congr he,?_⟩
  have heq := integral_congr_ae he
  rw [integral_sub (f := fun z => tanTerm G Y U f p z + meanTerm Y U f p z) (ht.add hm) hl,integral_add ht hm] at heq
  rw [linearForce_eq h hd]
  exact (eq_sub_iff_add_eq.mpr (by
    unfold tanForce meanForce lin bumpForce
    rw [← heq]
    abel))

lemma contact_norm {L : Mat} (hr : ‖recover L‖ ≤ R) : ‖contact L‖ ≤ R := by
  have he : ‖((0,0,1) : DataSpace)‖ = 1 := by simp [Prod.norm_def]
  exact ((recover L).le_of_opNorm_le hr (0,0,1)).trans_eq (by rw [he,mul_one])

lemma win_mass (hy : MapClass X Y w t) (hlen : w.h ≤ 1) :
    (winMeasure w t).real univ ≤ 1 := by
  rw [winMeasure,← univ_prod_univ,measureReal_prod_prod]
  simp only [probReal_univ,mul_one,measureReal_restrict_apply_univ,Window.interval,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hy.1.1)]
  have h := hy.1.2
  unfold Window.start
  linarith only [h,hlen]

lemma mean_estimate (h : LinearData K χ X Y U w f t ε b B B')
    (hR : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (hR0 : 0 ≤ R) (hr : ∀ s ∈ w.interval t, ∀ u, ‖recover (A Y s u)‖ ≤ R)
    (hlen : w.h ≤ 1) (p q : E) :
    ‖meanForce Y U w t f p - meanForce Y U w t f q‖ ≤ R * B * Λ w t f (td p q) := by
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  have hB := h.2.2.1
  have hP := powerWeight_nonneg w t f (td_nonneg p q)
  unfold meanForce
  rw [← integral_sub (mean_integrable h hR p) (mean_integrable h hR q)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_le_Λ w t f (td_nonneg p q) (td_le_one p q))
    (mul_nonneg hR0 hB))
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity) (win_mass h.2.2.2.2.1 hlen))
  apply norm_integral_le_of_norm_le_const
  filter_upwards [win_ae w t] with z hz
  simp only [meanTerm,← smul_sub,← map_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]
  have hc := contact_norm (hr z.1 hz z.2)
  have hu := (h.2.2.2.2.2.2.2.1 z.1 hz).1 p q
  refine (mul_le_mul_of_nonneg_left (((contact _).le_of_opNorm_le hc _).trans
    (mul_le_mul_of_nonneg_left hu hR0)) (abs_nonneg _)).trans ?_
  rw [← mul_assoc R,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weight_bound h (td_nonneg p q) (td_le_one p q) hz)
    (mul_nonneg hR0 hB)

end ColdSheet.Three.Geometry
