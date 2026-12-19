/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Time
import ColdSheet.Three.Before.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrating a time derivative up to an open endpoint -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ColdSheet.Three.BeforeTime
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {g : ℝ → E → G} {T t : ℝ} {b : ℝ → ℝ}

def primitive (u : E → G) (g : ℝ → E → G) (t : ℝ) (q : E) : G :=
  u q + ∫ s in Ico 0 t, g s q

omit [NormedSpace ℝ G] in
lemma cont_time (hc : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ)) (q : E) :
    ContinuousOn (fun s => g s q) (Ico 0 T) :=
  hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,mem_univ q⟩)

omit [NormedSpace ℝ G] in
lemma idem_integrable (hc : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hi : IntegrableOn b (Ico 0 T)) (hb : ∀ t ∈ Ico 0 T, ∀ q, ‖g t q‖ ≤ b t) (q : E) :
    IntegrableOn (fun s => g s q) (Ico 0 T) :=
  hi.mono' ((cont_time hc q).aestronglyMeasurable measurableSet_Ico)
    ((ae_restrict_mem measurableSet_Ico).mono fun s hs => hb s hs q)

lemma primitive_tendsto {u : E → G} (hT : 0 < T)
    (q : E) (hi : IntegrableOn (fun s => g s q) (Ico 0 T)) :
    Tendsto (fun t => primitive u g t q) (𝓝[<] T) (𝓝 (primitive u g T q)) := by
  have hc : ContinuousOn (fun t => ∫ s in Ico 0 t, g s q) (Icc 0 T) := by
    simp_rw [integral_Ico_eq_integral_Ioc]
    exact intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ico).mpr hi)
  have hm : 𝓝[<] T ≤ 𝓝[Icc 0 T] T := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),self_mem_nhdsWithin]
      with t ht ht' using ⟨le_of_lt ht,le_of_lt ht'⟩
  exact tendsto_const_nhds.add ((hc T (right_mem_Icc.mpr hT.le)).tendsto.mono_left hm)

lemma tail [CompleteSpace G] {f : ℝ → G} (ht : t ∈ Icc 0 T) (hi : IntegrableOn f (Ico 0 T)) :
    (∫ s in Ico 0 T, f s) - (∫ s in Ico 0 t, f s) = ∫ s in Ico t T, f s := by
  rw [← Ico_union_Ico_eq_Ico ht.1 ht.2,setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
    (hi.mono_set (Ico_subset_Ico_right ht.2)) (hi.mono_set (Ico_subset_Ico_left ht.1)),
    add_sub_cancel_left]

lemma tail_tendsto (hT : 0 < T) (hi : IntegrableOn b (Ico 0 T)) :
    Tendsto (fun t => ∫ s in Ico t T, b s) (𝓝[<] T) (𝓝 0) := by
  have h := primitive_tendsto (g := fun s _ => b s) (u := 0) hT 0 hi
  simp only [primitive,Pi.zero_apply,zero_add] at h
  have h' := (tendsto_const_nhds (x := ∫ s in Ico 0 T, b s)).sub h
  rw [sub_self] at h'
  refine h'.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),self_mem_nhdsWithin]
    with t ht ht' using tail ⟨le_of_lt ht,le_of_lt ht'⟩ hi

lemma primitive_eq [CompleteSpace G] {f : ℝ → E → G}
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 T ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hd : ∀ s ∈ Ioo 0 T, ∀ q, HasDerivAt (fun r => f r q) (g s q) s)
    (ht : t ∈ Ico 0 T) : primitive (f 0) g t = f t := by
  funext q
  have hs : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hi : IntervalIntegrable (fun s => g s q) volume 0 t := ((cont_time hg q).mono hs).intervalIntegrable_of_Icc ht.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((cont_time hf q).mono hs) (fun s h => hd s ⟨h.1,h.2.trans ht.2⟩ q) hi
  rw [primitive,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1,he]
  abel

variable {u : Field} {f : ℝ → Field}

def D (f : ℝ → Field) (s : ℝ) : E → Mat := fderiv ℝ (f s)

lemma primitive_deriv (hu : Differentiable ℝ u)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    (hi : IntegrableOn b (Ico 0 T))
    (hb : ∀ s ∈ Ico 0 T, ∀ q, ‖f s q‖ ≤ b s ∧ ‖D f s q‖ ≤ b s)
    (ht : t ≤ T) (q : E) :
    HasFDerivAt (primitive u f t) (primitive (fderiv ℝ u) (D f) t q) q := by
  have hs : Ico 0 t ⊆ Ico 0 T := Ico_subset_Ico_right ht
  have hint (p : E) : IntegrableOn (fun s => f s p) (Ico 0 t) :=
    (idem_integrable hf.continuousOn hi (fun s hs p => (hb s hs p).1) p).mono_set hs
  have hc : ContinuousOn (Function.uncurry (D f)) (Ico 0 T ×ˢ univ) :=
    continuousOn_label_derivative hf
  have hmeas := ((cont_time hc q).mono hs).aestronglyMeasurable
    (μ := volume) measurableSet_Ico
  have hd : HasFDerivAt (fun p => ∫ s in Ico 0 t, f s p) (∫ s in Ico 0 t, D f s q) q := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun p s => f s p) (F' := fun p s => D f s p) (bound := b)
      univ_mem (Eventually.of_forall fun p => (hint p).aestronglyMeasurable)
      (hint q) hmeas ?_ (hi.mono_set hs) ?_
    · exact (ae_restrict_mem measurableSet_Ico).mono fun s h p _ => (hb s (hs h) p).2
    · exact (ae_restrict_mem measurableSet_Ico).mono fun s h p _ =>
        ((slice_smooth hf (hs h)).differentiable (by simp) p).hasFDerivAt
  exact (hu q).hasFDerivAt.add hd

end ColdSheet.Three.BeforeTime
