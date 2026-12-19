/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Step
import ColdSheet.Three.Before.Maximal

/-! # Construction of both terminal values from the label force -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ColdSheet.Three
open BeforeTime
variable {Γ φ : Potential} {K : Field} {X : Sheet} {T β : ℝ} {w : ℝ → ℝ}

def closeSheet (K : Field) (X : Sheet) : Sheet where
  x := primitive (X.x 0) X.v
  v := primitive (X.v 0) (fun t => F K (X.x t))

lemma close_eq (h : SmoothSheet K φ X (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (closeSheet K X).x t = X.x t ∧ (closeSheet K X).v t = X.v t := by
  refine ⟨primitive_eq h.2.2.1.continuousOn h.2.2.2.1.continuousOn ?_ ht,
    primitive_eq (g := fun s => F K (X.x s)) h.2.2.2.1.continuousOn h.smooth_force.continuousOn ?_ ht⟩
  · exact fun s hs q => ((h.2.1 s ⟨hs.1.le,hs.2⟩).2.2 q).hasDerivAt (Ico_mem_nhds hs.1 hs.2)
  · exact fun s hs q => ((h.2.2.2.2 s ⟨hs.1.le,hs.2⟩ q).2).hasDerivAt (Ico_mem_nhds hs.1 hs.2)

theorem close_regular (hg : IsGreen Γ K) (h : Classical K φ X (Ico 0 T))
    (hT : 0 < T) (hβ : β ≤ 1)
    (hi : IntegrableOn w (Ico 0 T))
    (hb : ∀ t ∈ Ico 0 T, ∀ q, ‖fderiv ℝ (F K (X.x t)) q‖ ≤ w t)
    (hh : ∀ t ∈ Ico 0 T, HolderBound (fderiv ℝ (F K (X.x t))) β (w t)) :
    let Y := closeSheet K X
    (∀ q, Tendsto (fun s => Y.x s q) (𝓝[<] T) (𝓝 (Y.x T q)) ∧
      Tendsto (fun s => Y.v s q) (𝓝[<] T) (𝓝 (Y.v T q))) ∧
    Differentiable ℝ (Y.x T) ∧ Differentiable ℝ (Y.v T) ∧
    HolderLimit (A Y) T β ∧ HolderLimit (DV Y) T β ∧
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 T, HolderBound (A Y t) β B ∧ HolderBound (DV Y t) β B := by
  let f := fun s => F K (X.x s)
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hx := slice_smooth h.1.2.2.1 h0
  have hv := slice_smooth h.1.2.2.2.1 h0
  have hvp := (h.1.2.1 0 h0).2.1
  have hxp : Periodic3 (fderiv ℝ (X.x 0)) := by
    rw [h.1.1.1]
    intro p q _
    rw [fderiv_id,fderiv_id]
  have hfd : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ) := h.1.smooth_force
  have hfb (s) (hs : s ∈ Ico 0 T) (q) : ‖f s q‖ ≤ w s ∧ ‖D f s q‖ ≤ w s :=
    ⟨h.force_bound hg hs (hb s hs) q,hb s hs q⟩
  obtain ⟨hvl,hvd,hvh,B,hB,hB'⟩ := step_regular hT hβ hv hvp.derivative hfd hi hfb hh
  obtain ⟨C,_,hC⟩ := step_uniform hT hβ hv hvp hfd hi hfb hh
  have hvc (s) (hs : s ∈ Ico 0 T) :
      (∀ q, ‖X.v s q‖ ≤ C ∧ ‖D X.v s q‖ ≤ C) ∧ HolderBound (D X.v s) β C := by
    have he : primitive (X.v 0) f s = X.v s := (close_eq h.1 hs).2
    have hc := hC s ⟨hs.1,hs.2.le⟩
    simp only [D,he] at hc
    exact hc
  have hic : IntegrableOn (fun _ => C) (Ico (0:ℝ) T) := integrableOn_const
    measure_Ico_lt_top.ne
  obtain ⟨hxl,hxd,hxh,D',hd,hd'⟩ := step_regular hT hβ hx hxp h.1.2.2.2.1 hic
    (fun s hs => (hvc s hs).1) (fun s hs => (hvc s hs).2)
  refine ⟨fun q => ⟨hxl q,hvl q⟩,hxd,hvd,hxh,hvh,max D' B,hd.trans_le (le_max_left _ _),?_⟩
  intro t ht
  exact ⟨fun p q => (hd' t ht p q).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.rpow_nonneg (td_nonneg _ _) _)),
    fun p q => (hB' t ht p q).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg (td_nonneg _ _) _))⟩

theorem close_inputs (hg : IsGreen Γ K) (h : Classical K φ X (Ico 0 T)) (hT : 0 < T)
    (hj : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c*(T-t) ≤ J X t q)
    (hF : ∀ β ∈ Ioo (0:ℝ) 1, ∃ w : ℝ → ℝ, IntegrableOn w (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ q, ‖fderiv ℝ (F K (X.x t)) q‖ ≤ w t) ∧
      ∀ t ∈ Ico 0 T, HolderBound (fderiv ℝ (F K (X.x t))) β (w t)) :
    Classical K φ (closeSheet K X) (Ico 0 T) ∧ Inputs (closeSheet K X) T := by
  have hr (β : ℝ) (hβ : β ∈ Ioo (0:ℝ) 1) :=
    close_regular hg h hT hβ.2.le (hF β hβ).choose_spec.1
      (hF β hβ).choose_spec.2.1 (hF β hβ).choose_spec.2.2
  have h' := hr (1/2) ⟨by norm_num,by norm_num⟩
  refine ⟨h.congr_interval hT (fun _ ht => close_eq h.1 ht),?_,h'.1,h'.2.1,h'.2.2.1,
    fun β hβ => (hr β hβ).2.2.2⟩
  obtain ⟨c,hc,hc'⟩ := hj
  refine ⟨c,hc,fun t ht q => ?_⟩
  rw [J,A,(close_eq h.1 ht).1]
  exact hc' t ht q

end ColdSheet.Three
