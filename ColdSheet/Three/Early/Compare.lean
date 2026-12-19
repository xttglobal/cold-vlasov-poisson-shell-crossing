/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Source
import ColdSheet.Three.Early.Jet
import ColdSheet.Three.Early.Choose
import ColdSheet.Three.Geometry.EarlyCount

/-! # A priori comparison on a compact interval of classical flow -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace ColdSheet.Three.Early
variable {Γ φ χ : Potential} {K H : Field} {X Y : Sheet} {τ S T ε a : ℝ}

lemma soft_ico (h : SoftSheet K χ ε φ Y T) :
    SmoothSheet (softened K χ ε) φ Y (Ico 0 T) := by
  refine ⟨h.1,?_,h.2.2.1.mono (prod_mono_left Ico_subset_Icc_self),
    h.2.2.2.1.mono (prod_mono_left Ico_subset_Icc_self),?_⟩
  · intro t ht
    obtain ⟨hl,hp,hd⟩ := h.2.1 t (Ico_subset_Icc_self ht)
    exact ⟨hl,hp,fun q => (hd q).mono Ico_subset_Icc_self⟩
  · intro t ht q
    obtain ⟨hi,hd⟩ := h.2.2.2.2 t (Ico_subset_Icc_self ht) q
    exact ⟨hi,hd.mono Ico_subset_Icc_self⟩

lemma jet_path (h : SmoothSheet H φ Y (Ico 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : E × E) :
    HasDerivAt (fun s => jet (Y.x s) i) (jet (Y.v t) i) t ∧
    HasDerivAt (fun s => jet (Y.v s) i) (jet (F H (Y.x t)) i) t := by
  have hh := Ioo_subset_Ico_self ht
  have hn := Ico_mem_nhds ht.1 ht.2
  exact ⟨jet_deriv h.2.2.1 ht (fun q => ((h.2.1 t hh).2.2 q).hasDerivAt hn) i,
    jet_deriv h.2.2.2.1 ht (fun q => (h.2.2.2.2 t hh q).2.hasDerivAt hn) i⟩

theorem compare (hc : SmoothSheet K φ X (Ico 0 τ)) (hy : SmoothSheet H φ Y (Ico 0 T))
    (hS : S < τ) (hST : S < T) (he : 0 < ε) (ha : 0 < a)
    (hf : ∀ t ∈ Ioo 0 S, (∀ q, ‖A Y t q - A X t q‖ ≤ major ε a t) →
      ∀ q, ‖F H (Y.x t) q - F K (X.x t) q‖ ≤ a^2 * major ε a t ∧
        ‖fderiv ℝ (F H (Y.x t)) q - fderiv ℝ (F K (X.x t)) q‖ ≤ a^2 * major ε a t)
    (t) (ht : t ∈ Icc 0 S) (q : E) :
    (‖Y.x t q - X.x t q‖ ≤ major ε a t ∧ ‖A Y t q - A X t q‖ ≤ major ε a t) ∧
    (‖Y.v t q - X.v t q‖ ≤ a * major ε a t ∧ ‖DV Y t q - DV X t q‖ ≤ a * major ε a t) := by
  let x := fun s i => jet (Y.x s) i - jet (X.x s) i
  let v := fun s i => jet (Y.v s) i - jet (X.v s) i
  let f := fun s i => jet (F H (Y.x s)) i - jet (F K (X.x s)) i
  have hx : ContinuousOn (uncurry x) (Icc 0 S ×ˢ indices) :=
    (jet_continuous hy.2.2.1 hST).sub (jet_continuous hc.2.2.1 hS)
  have hv : ContinuousOn (uncurry v) (Icc 0 S ×ˢ indices) :=
    (jet_continuous hy.2.2.2.1 hST).sub (jet_continuous hc.2.2.2.1 hS)
  have h0 (i) (_ : i ∈ indices) : ‖x 0 i‖ ≤ ε/4 ∧ ‖v 0 i‖ ≤ a*ε/4 := by
    simp only [x,v,hy.1.1,hy.1.2,hc.1.1,hc.1.2,sub_self,norm_zero]
    constructor <;> positivity
  have hd (u) (hu : u ∈ Ioo 0 S) (i) (_ : i ∈ indices) :
      HasDerivAt (fun s => x s i) (v u i) u ∧ HasDerivAt (fun s => v s i) (f u i) u := by
    have h₁ := jet_path hy ⟨hu.1,hu.2.trans hST⟩ i
    have h₂ := jet_path hc ⟨hu.1,hu.2.trans hS⟩ i
    exact ⟨h₁.1.sub h₂.1,h₁.2.sub h₂.2⟩
  have hpos (u) : 0 ≤ major ε a u := by unfold major; positivity
  have hforce (u) (hu : u ∈ Ioo 0 S) (h : ∀ i ∈ indices, ‖x u i‖ ≤ major ε a u) :
      ∀ i ∈ indices, ‖f u i‖ ≤ a^2 * major ε a u := by
    have h₁ := (hc.2.1 u ⟨hu.1.le,hu.2.trans hS⟩).1
    have h₂ := (hy.2.1 u ⟨hu.1.le,hu.2.trans hST⟩).1
    exact fun _ hi => jet_le (hf u hu (fun p => (of_pos_jet (hpos u) h₁ h₂ h p).2)) hi
  have hm := barrier he ha compact_indices hx (fun i hi => hv.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hi⟩)) h0 hd hforce t ht
  have h₁ := hc.2.1 t (Icc_subset_Ico_right hS ht)
  have h₂ := hy.2.1 t (Icc_subset_Ico_right hST ht)
  exact ⟨of_pos_jet (hpos t) h₁.1 h₂.1 (fun i hi => (hm i hi).1) q,
    of_vel_jet (mul_nonneg ha.le (hpos t)) h₁.2.1 h₂.2.1 (fun i hi => (hm i hi).2) q⟩

end ColdSheet.Three.Early
