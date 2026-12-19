/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Statement

/-! # The maximal interval as a union of classical intervals -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three

variable {K : Field} {φ : Potential} {X Y : Sheet} {T : ℝ}

/-- Agreement on the common interval, only for classical solutions. -/
def ClassicalAgreement (K : Field) (φ : Potential) : Prop :=
  ∀ (S U : ℝ) (Y Z : Sheet), Classical K φ Y (Ico 0 S) → Classical K φ Z (Ico 0 U) →
    ∀ t ∈ Ico 0 S, t ∈ Ico 0 U → Y.x t = Z.x t ∧ Y.v t = Z.v t

lemma Classical.congr_interval (hY : Classical K φ Y (Ico 0 T))
    (hT : 0 < T) (h : ∀ t ∈ Ico 0 T, X.x t = Y.x t ∧ X.v t = Y.v t) :
    Classical K φ X (Ico 0 T) := by
  have h0 := h 0 ⟨le_rfl,hT⟩
  refine ⟨⟨⟨h0.1.trans hY.1.1.1, h0.2.trans hY.1.1.2⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [(h t ht).1, (h t ht).2]
    obtain ⟨hl,hp,hd⟩ := hY.1.2.1 t ht
    exact ⟨hl,hp,fun q => (hd q).congr_of_mem
      (fun s hs => congrFun (h s hs).1 q) ht⟩
  · exact hY.1.2.2.1.congr fun z hz => congrFun (h z.1 hz.1).1 z.2
  · exact hY.1.2.2.2.1.congr fun z hz => congrFun (h z.1 hz.1).2 z.2
  · intro t ht q
    rw [(h t ht).1]
    obtain ⟨ha,hd⟩ := hY.1.2.2.2.2 t ht q
    exact ⟨ha,hd.congr_of_mem (fun s hs => congrFun (h s hs).2 q) ht⟩
  · intro t ht q
    rw [J, A, (h t ht).1]
    exact hY.2 t ht q

lemma classical_of_prefixes
    (hp : ∀ t ∈ Ico 0 T, ∃ S : ℝ, t < S ∧ Classical K φ X (Ico 0 S)) (hT : 0 < T) :
    Classical K φ X (Ico 0 T) := by
  have hI {t S : ℝ} (ht : t < S) : Ico 0 S ∈ 𝓝[Ico 0 T] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
      with u hu hu' using ⟨hu.1,hu'⟩
  have hpair {z : ℝ × E} {S : ℝ} (ht : z.1 < S) :
      (Ico 0 S ×ˢ (univ : Set E)) ∈ 𝓝[Ico 0 T ×ˢ univ] z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt (Iio_mem_nhds ht))] with p hp hp'
    exact ⟨⟨hp.1.1,hp'⟩,mem_univ _⟩
  obtain ⟨_,_,h0⟩ := hp 0 ⟨le_rfl,hT⟩
  refine ⟨⟨h0.1.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨S,hS,hX⟩ := hp t ht
    obtain ⟨hl,hv,hd⟩ := hX.1.2.1 t ⟨ht.1,hS⟩
    exact ⟨hl,hv,fun q => (hd q).mono_of_mem_nhdsWithin (hI hS)⟩
  · intro z hz
    obtain ⟨S,hS,hX⟩ := hp _ hz.1
    exact (hX.1.2.2.1 z ⟨⟨hz.1.1,hS⟩,hz.2⟩).mono_of_mem_nhdsWithin (hpair hS)
  · intro z hz
    obtain ⟨S,hS,hX⟩ := hp _ hz.1
    exact (hX.1.2.2.2.1 z ⟨⟨hz.1.1,hS⟩,hz.2⟩).mono_of_mem_nhdsWithin (hpair hS)
  · intro t ht q
    obtain ⟨S,hS,hX⟩ := hp t ht
    obtain ⟨ha,hd⟩ := hX.1.2.2.2.2 t ⟨ht.1,hS⟩ q
    exact ⟨ha,hd.mono_of_mem_nhdsWithin (hI hS)⟩
  · intro t ht q
    obtain ⟨S,hS,hX⟩ := hp t ht
    exact hX.2 t ⟨ht.1,hS⟩ q

theorem maximal_classical (hlocal : (times K φ).Nonempty)
    (hfinite : BddAbove (times K φ)) (hu : ClassicalAgreement K φ) :
    0 < tStar K φ ∧ ∃ X, Classical K φ X (Ico 0 (tStar K φ)) := by
  classical
  have hT := lt_csSup_of_lt hfinite hlocal.choose_spec hlocal.choose_spec.1
  have hex (t : ℝ) (ht : t < tStar K φ) :
      ∃ S, t < S ∧ ∃ Y, Classical K φ Y (Ico 0 S) := by
    obtain ⟨S,hS,htS⟩ := exists_lt_of_lt_csSup hlocal ht
    exact ⟨S,htS,hS.2⟩
  choose S hS Y hY using hex
  let P : ℝ → Sheet := fun t => if h : t < tStar K φ then Y t h else ⟨0,0⟩
  let X : Sheet := ⟨fun t => (P t).x t,fun t => (P t).v t⟩
  refine ⟨hT,X,classical_of_prefixes ?_ hT⟩
  intro t ht
  obtain ⟨U,hU,htu⟩ := exists_lt_of_lt_csSup hlocal ht.2
  obtain ⟨Z,hZ⟩ := hU.2
  refine ⟨U,htu,hZ.congr_interval hU.1 ?_⟩
  intro r hr
  have hrt : r < tStar K φ := hr.2.trans_le (le_csSup hfinite hU)
  have hp : P r = Y r hrt := dif_pos hrt
  change (P r).x r = Z.x r ∧ (P r).v r = Z.v r
  rw [hp]
  exact hu _ _ _ _ (hY r hrt) hZ r ⟨hr.1,hS r hrt⟩ hr

end ColdSheet.Three
