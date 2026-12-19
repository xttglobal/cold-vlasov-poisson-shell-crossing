/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.TangentSlice

/-! # Integrating the tangential term over the window -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K G : Field} {χ : Potential} {X Y : Sheet} {U : ℝ → Field} {w : Window}
  {f : ℝ → ℝ} {t ε b B B' β C D : ℝ} {p q : E}

def tanTerm (G : Field) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ)
    (p : E) (z : ℝ × E) :=
  f z.1 • tangential G (Y.x z.1) (U z.1) p z.2

def tanForce (G : Field) (Y : Sheet) (U : ℝ → Field) (w : Window)
    (t : ℝ) (f : ℝ → ℝ) (p : E) :=
  ∫ z, tanTerm G Y U f p z ∂winMeasure w t

lemma tan_integrable (h : LinearData K χ X Y U w f t ε b B B')
    (hg : ContDiff ℝ 1 G)
    (hR : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (p : E) : Integrable (tanTerm G Y U f p) (winMeasure w t) := by
  obtain ⟨_,_,_,_,hy,_,hu,_,hf,_,_⟩ := h
  let S := w.interval t ×ˢ cube
  have hY := regularity_continuousOn_x hy.2.1
  have hsub : S ⊆ w.interval t ×ˢ (univ : Set E) := prod_mono_right (subset_univ _)
  have hmap : MapsTo (fun z : ℝ × E => (z.1,p)) S (w.interval t ×ˢ univ) :=
    fun z hz => ⟨hz.1,mem_univ _⟩
  have hc : ContinuousOn (fun z : ℝ × E => (z.1,p)) S :=
    (continuous_fst.prodMk continuous_const).continuousOn
  have hy' := (hY.comp hc hmap).sub (hY.mono hsub)
  have hu' := (hu.comp hc hmap).sub (hu.mono hsub)
  have hf' : ContinuousOn (fun z : ℝ × E => f z.1) S :=
    hf.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hL := hy.2.1.2.2.1.mono hsub
  have hr : ContinuousOn (fun z : ℝ × E => recover (A Y z.1 z.2)) S := by
    intro z hz
    have hrec : ContinuousAt recover (Function.uncurry (A Y) z) :=
      (recover_smooth (hR z.1 hz.1 z.2)).continuousAt
    exact hrec.comp_continuousWithinAt (hL z hz)
  have hd : ContinuousOn (fun z : ℝ × E => row G (Y.x z.1) p z.2) S :=
    ((hg.continuous_fderiv one_ne_zero).comp_continuousOn hy').clm_comp hL
  have ht : ContinuousOn (tanTerm G Y U f p) S :=
    hf'.smul ((hr.clm_apply (hd.prodMk continuousOn_const)).clm_apply hu')
  have hh : IntegrableOn (tanTerm G Y U f p) S (volume.prod dq) :=
    ht.integrableOn_compact (isCompact_Icc.prod isCompact_cube)
  unfold IntegrableOn S at hh
  rwa [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem ae_mem_cube] at hh

lemma time_bound {d : ℝ} {v : ℝ → E} {g : ℝ → ℝ}
    (h : LinearData K χ X Y U w f t ε b B B') (hC : 0 ≤ C)
    (hd : d ∈ Ioc (0:ℝ) 1) (hg : IntegrableOn g (w.interval t))
    (hpos : ∀ z, 0 ≤ g z) (hcost : (∫ s in w.interval t, g s) ≤ D*(1-Real.log d))
    (hb : ∀ s ∈ w.interval t, ‖v s‖ ≤ C * d ^ w.α s * g s) :
    ‖∫ s in w.interval t, f s • v s‖ ≤ C * D * Λ w t f d := by
  let P := powerWeight w t f d
  have hP : 0 ≤ P := powerWeight_nonneg w t f hd.1.le
  have h₁ : ‖∫ s in w.interval t, f s • v s‖ ≤ ∫ s in w.interval t, C * P * g s := by
    refine norm_integral_le_of_norm_le (Integrable.const_mul hg (C*P)) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (w.interval t) from measurableSet_Icc)]
      with s hs
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg _)).trans ?_
    rw [← mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (weight_bound h hd.1.le hd.2 hs) hC) (hpos _)
  rw [integral_const_mul] at h₁
  refine (h₁.trans (mul_le_mul_of_nonneg_left hcost (mul_nonneg hC hP))).trans_eq ?_
  change C * P * (D*(1-Real.log d)) = C * D * (P*(1-Real.log d))
  ring

lemma tan_time (h : LinearData K χ X Y U w f t ε b B B') (hg : ContDiff ℝ 1 G)
    (hR : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (hε : ε ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hd : 0 < td p q)
    (hgrade : ∀ d ∈ Ioc (0:ℝ) 1,
      let g := fun z => graded β d (radii Y ε p q z)
      Integrable g (winMeasure w t) ∧ (∫ z, g z ∂winMeasure w t) ≤ D*(1-Real.log d))
    (hb : ∀ s ∈ w.interval t,
      let r := radius ε (Y.x s) p q
      ‖∫ u, tangential G (Y.x s) (U s) p u - tangential G (Y.x s) (U s) q u ∂dq‖ ≤
        C * td p q ^ w.α s *
          ((∫ u, graded β (td p q) (r u) ∂dq) + (∫ u, graded β 1 (r u) ∂dq))) :
    ‖tanForce G Y U w t f p - tanForce G Y U w t f q‖ ≤ C * (2*D) * Λ w t f (td p q) := by
  let g (d s : ℝ) := ∫ u, graded β d (radii Y ε p q (s,u)) ∂dq
  let v (s) := ∫ u, tangential G (Y.x s) (U s) p u - tangential G (Y.x s) (U s) q u ∂dq
  have hi := tan_integrable h hg hR
  have he : tanForce G Y U w t f p - tanForce G Y U w t f q =
      ∫ s in w.interval t, f s • v s := by
    unfold tanForce
    rw [← integral_sub (hi p) (hi q),winMeasure,integral_prod (fun z => tanTerm G Y U f p z - tanTerm G Y U f q z) ((hi p).sub (hi q))]
    simp only [v,tanTerm,← smul_sub,integral_smul]
  have hd' : td p q ∈ Ioc (0:ℝ) 1 := ⟨hd,td_le_one p q⟩
  obtain ⟨h₁,h₁'⟩ := hgrade (td p q) hd'
  obtain ⟨h₂,h₂'⟩ := hgrade 1 ⟨one_pos,le_rfl⟩
  have hpos (d) (hd : 0 < d) (s) : 0 ≤ g d s :=
    integral_nonneg fun u => graded_nonneg β hd
      (hε.1.trans_le (radius_bounds hε (Y.x s) p q u).1)
  rw [he]
  refine time_bound (g := fun s => g (td p q) s + g 1 s) h hC hd'
    (h₁.integral_prod_left.add h₂.integral_prod_left)
    (fun s => add_nonneg (hpos _ hd s) (hpos _ one_pos s)) ?_ hb
  rw [integral_add h₁.integral_prod_left h₂.integral_prod_left]
  rw [winMeasure,integral_prod _ h₁] at h₁'
  rw [winMeasure,integral_prod _ h₂] at h₂'
  refine (add_le_add h₁' h₂').trans ?_
  rw [Real.log_one,sub_zero,mul_one]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hD (Real.log_nonpos hd.le hd'.2)]

end ColdSheet.Three.Geometry
