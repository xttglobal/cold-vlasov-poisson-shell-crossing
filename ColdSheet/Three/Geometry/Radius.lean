/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.GradedIntegral
import ColdSheet.Three.Geometry.LinearBound

/-! # The common scale for two observations -/
noncomputable section
open Set Filter MeasureTheory
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (region)

variable {ε β d M D t : ℝ} {F : Field} {Y : Sheet} {w : Window}

def radius (ε : ℝ) (F : Field) (p q u : E) :=
  min 1 (min (ε + td (F p) (F u)) (ε + td (F q) (F u)))

lemma radius_bounds (hε : ε ∈ Ioc (0:ℝ) 1) (F : Field) (p q u) :
    radius ε F p q u ∈ Icc ε 1 :=
  ⟨le_min hε.2 (le_min (le_add_of_nonneg_right (td_nonneg _ _))
    (le_add_of_nonneg_right (td_nonneg _ _))),min_le_left _ _⟩

lemma cont_td {Z : Type*} [TopologicalSpace Z] {f g : Z → E} {S : Set Z}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun z => td (f z) (g z)) S := by
  have h := continuous_td.comp_continuousOn (hf.prodMk hg)
  simp only [Function.comp_def] at h
  exact h

lemma radius_cont (hF : Continuous F) (ε : ℝ) (p q : E) :
    Continuous (radius ε F p q) := by
  have hh (u : E) : Continuous (fun z => td (F u) (F z)) :=
    continuousOn_univ.mp (cont_td (continuousOn_const (c := F u)) hF.continuousOn)
  unfold radius
  exact (continuous_const (y := (1:ℝ))).min
    (((continuous_const (y := ε)).add (hh p)).min ((continuous_const (y := ε)).add (hh q)))

lemma radius_periodic (hF : Lift F) (ε : ℝ) (p q : E) : Periodic3 (radius ε F p q) := by
  intro x y h
  unfold radius td
  rw [lift_td_eq hF h]

lemma radius_lip (hM : 0 ≤ M) (hF : ∀ x y, td (F x) (F y) ≤ M * td x y)
    (ε : ℝ) (p q x y : E) : |radius ε F p q x - radius ε F p q y| ≤ M * ‖x-y‖ := by
  have hh (z) : |(ε + td (F z) (F x)) - (ε + td (F z) (F y))| ≤ M * ‖x-y‖ := by
    have hb := (hF x y).trans (mul_le_mul_of_nonneg_left (td_le_norm_sub x y) hM)
    have h₁ := td_triangle (F z) (F y) (F x)
    rw [td_comm (F y) (F x)] at h₁
    exact abs_le.mpr ⟨by linarith only [td_triangle (F z) (F x) (F y),hb],
      by linarith only [h₁,hb]⟩
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    (by rw [sub_self,abs_zero]; positivity) ((abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (hh p) (hh q))))

def radii (Y : Sheet) (ε : ℝ) (p q : E) (z : ℝ × E) := radius ε (Y.x z.1) p q z.2

lemma radii_continuousOn (hy : Regularity Y (w.interval t)) (ε : ℝ) (p q) :
    ContinuousOn (radii Y ε p q) (w.interval t ×ˢ univ) := by
  have hx := regularity_continuousOn_x hy
  have hu (u : E) : ContinuousOn (fun z : ℝ × E => Y.x z.1 u) (w.interval t ×ˢ univ) := by
    have hc : ContinuousOn (fun z : ℝ × E => (z.1,u)) (w.interval t ×ˢ univ) :=
      (continuous_fst.prodMk continuous_const).continuousOn
    exact hx.comp hc (fun _ h => ⟨h.1,mem_univ _⟩)
  have hh (u : E) := (continuousOn_const (c := ε)).add (cont_td (hu u) hx)
  unfold radii radius
  exact (continuousOn_const (c := (1:ℝ))).inf ((hh p).inf (hh q))

lemma radii_count (hD : 0 < D) (hc : BallCount Y (w.interval t) D) (hε : 0 < ε)
    (p q : E) (j : ℕ) :
    (winMeasure w t).real (region (radii Y ε p q) j) ≤ (2*D) * ((j:ℝ)+1) * scale j^3 := by
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  let S (p : E) := {z : ℝ × E | td (Y.x z.1 p) (Y.x z.1 z.2) ≤ scale j}
  have hsub : region (radii Y ε p q) j ⊆ S p ∪ S q := by
    intro z hz
    change min 1 (min (ε + td _ _) (ε + td _ _)) ≤ scale j at hz
    rcases min_le_iff.mp hz with h|h
    · exact Or.inl ((td_le_one _ _).trans h)
    rcases min_le_iff.mp h with h|h
    · exact Or.inl ((le_add_of_nonneg_left hε.le).trans h)
    · exact Or.inr ((le_add_of_nonneg_left hε.le).trans h)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hc p j) (hc q j)).trans_eq ?_))
  ring

theorem graded_radius_bound (hD : 0 < D) (hb : 0 < β) (hb1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Window) (t : ℝ) (Y : Sheet),
      Regularity Y (w.interval t) → BallCount Y (w.interval t) D →
      ∀ ε ∈ Ioc (0:ℝ) 1, ∀ p q : E, ∀ d ∈ Ioc (0:ℝ) 1,
        let g := fun z => graded β d (radii Y ε p q z)
        Integrable g (winMeasure w t) ∧ (∫ z, g z ∂winMeasure w t) ≤ C*(1-Real.log d) := by
  classical
  obtain ⟨C,hC,h⟩ := graded_integral (by positivity : 0 < 2*D) hb hb1
  refine ⟨C,hC,fun w t Y hy hc ε hε p q d hd => ?_⟩
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  let S := w.interval t ×ˢ (univ : Set E)
  let L := S.piecewise (radii Y ε p q) (fun _ => (1:ℝ))
  have hm : Measurable L := (radii_continuousOn hy ε p q).measurable_piecewise
    continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
  have hl (z) : L z ∈ Icc ε 1 := by
    by_cases hz : z ∈ S
    · rw [show L z = radii Y ε p q z from piecewise_eq_of_mem _ _ _ hz]
      exact radius_bounds hε _ _ _ _
    · rw [show L z = 1 from piecewise_eq_of_notMem _ _ _ hz]
      exact ⟨hε.2,le_rfl⟩
  have heq : L =ᵐ[winMeasure w t] radii Y ε p q := by
    have ht : ∀ᵐ z ∂winMeasure w t, z.1 ∈ w.interval t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    exact ht.mono fun z hz => piecewise_eq_of_mem _ _ _ (show z ∈ S from ⟨hz,mem_univ _⟩)
  have he : (fun z => graded β d (L z)) =ᵐ[winMeasure w t]
      fun z => graded β d (radii Y ε p q z) := heq.fun_comp (graded β d)
  refine ⟨(graded_integrable hb hd.1 hε.1 hm (fun z => (hl z).1)).congr he,?_⟩
  refine (integral_congr_ae he).symm.trans_le (h _ d ε hd hε.1 L hm (fun z => (hl z).1)
    (fun z => (hl z).2) fun j => ?_)
  have hr : region L j =ᵐ[winMeasure w t] region (radii Y ε p q) j := by
    filter_upwards [heq] with z hz
    exact congrArg (fun v => v ≤ scale j) hz
  rw [measureReal_congr hr]
  exact radii_count hD hc hε.1 p q j

end ColdSheet.Three.Geometry
