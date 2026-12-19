/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Agreement

/-! # Restarting a classical trajectory on an overlapping time interval

Time translation keeps the label measure fixed. Uniqueness on the overlap
lets us glue on two relatively open sets, with no one-sided jet matching. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three
variable {Γ φ : Potential} {K : Field} {X Y : Sheet} {T δ s : ℝ}

private def follows (K : Field) (X : Sheet) (I : Set ℝ) : Prop :=
  Kinematic X I ∧
  ContDiffOn ℝ ∞ (Function.uncurry X.x) (I ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry X.v) (I ×ˢ univ) ∧
  (∀ t ∈ I, ∀ q, Absolute K (X.x t) q ∧
    HasDerivWithinAt (fun r => X.v r q) (F K (X.x t) q) I t) ∧
  ∀ t ∈ I, ∀ q, 0 < J X t q

private lemma follows_translate {I U : Set ℝ} (h : follows K X I)
    (hs : MapsTo (fun t => t+s) U I) (he : ∀ t ∈ U, Y.x t = X.x (t+s) ∧ Y.v t = X.v (t+s)) :
    follows K Y U := by
  have hd (t : ℝ) : HasDerivWithinAt (fun r => r+s) (1:ℝ) U t :=
    ((hasDerivAt_id' t).add_const s).hasDerivWithinAt
  have hm : MapsTo (fun z : ℝ × E => (z.1+s,z.2)) (U ×ˢ univ) (I ×ˢ univ) :=
    fun _ hz => ⟨hs hz.1,mem_univ _⟩
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × E => (z.1+s,z.2)) (U ×ˢ univ) :=
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
  refine ⟨?_,(h.2.1.comp hc hm).congr ?_,(h.2.2.1.comp hc hm).congr ?_,?_,?_⟩
  · intro t ht
    rw [(he t ht).1,(he t ht).2]
    obtain ⟨hl,hp,hv⟩ := h.1 _ (hs ht)
    refine ⟨hl,hp,fun q => ?_⟩
    have hd' := (hv q).scomp t (hd t) hs
    rw [one_smul] at hd'
    exact hd'.congr_of_mem (fun u hu => congrFun (he u hu).1 q) ht
  · exact fun z hz => congrFun (he z.1 hz.1).1 z.2
  · exact fun z hz => congrFun (he z.1 hz.1).2 z.2
  · intro t ht q
    rw [(he t ht).1]
    obtain ⟨ha,hv⟩ := h.2.2.2.1 _ (hs ht) q
    have hd' := hv.scomp t (hd t) hs
    rw [one_smul] at hd'
    exact ⟨ha,hd'.congr_of_mem (fun u hu => congrFun (he u hu).2 q) ht⟩
  · intro t ht q
    rw [J,A,(he t ht).1]
    exact h.2.2.2.2 _ (hs ht) q

private lemma follows_local {I : Set ℝ} (h : ∀ t ∈ I, ∃ U ∈ 𝓝[I] t, t ∈ U ∧ follows K X U) :
    follows K X I := by
  have hp {t : ℝ} {U : Set ℝ} (hu : U ∈ 𝓝[I] t) (q : E) :
      U ×ˢ (univ : Set E) ∈ 𝓝[I ×ˢ univ] (t,q) := by
    have hd : Tendsto Prod.fst (𝓝[I ×ˢ (univ : Set E)] (t,q)) (𝓝[I] t) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hz.1)
    filter_upwards [hd hu] with z hz using ⟨hz,mem_univ _⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨U,hu,ht',hU⟩ := h t ht
    obtain ⟨hl,hp',hd⟩ := hU.1 t ht'
    exact ⟨hl,hp',fun q => (hd q).mono_of_mem_nhdsWithin hu⟩
  · rintro ⟨t,q⟩ ht
    obtain ⟨U,hu,ht',hU⟩ := h t ht.1
    exact (hU.2.1 _ ⟨ht',mem_univ q⟩).mono_of_mem_nhdsWithin (hp hu q)
  · rintro ⟨t,q⟩ ht
    obtain ⟨U,hu,ht',hU⟩ := h t ht.1
    exact (hU.2.2.1 _ ⟨ht',mem_univ q⟩).mono_of_mem_nhdsWithin (hp hu q)
  · intro t ht q
    obtain ⟨U,hu,ht',hU⟩ := h t ht
    obtain ⟨ha,hd⟩ := hU.2.2.2.1 t ht' q
    exact ⟨ha,hd.mono_of_mem_nhdsWithin hu⟩
  · intro t ht q
    obtain ⟨_,_,ht',hU⟩ := h t ht
    exact hU.2.2.2.2 t ht' q

theorem extend_of_overlap (hg : IsGreen Γ K) (hX : Classical K φ X (Ico 0 T))
    (hY : LocalMotion K Y δ) (hs : s ∈ Ico 0 T) (ht : T < s+δ)
    (hx : Y.x 0 = X.x s) (hv : Y.v 0 = X.v s) : ∃ U ∈ times K φ, T < U := by
  let W : Sheet := ⟨fun u => X.x (u+s),fun u => X.v (u+s)⟩
  have hw : LocalMotion K W (T-s) := by
    refine follows_translate (s := s) (I := Ico 0 T) (X := X) hX.motion ?_ (fun _ _ => ⟨rfl,rfl⟩)
    exact fun u hu => ⟨add_nonneg hu.1 hs.1, (lt_sub_iff_add_lt.mp hu.2)⟩
  have h0 := hs.1.trans_lt hs.2
  let Z : Sheet := ⟨fun u => if u < T then X.x u else Y.x (u-s),
    fun u => if u < T then X.v u else Y.v (u-s)⟩
  have hi : Initial φ Z := by simp only [Initial,Z,if_pos h0]; exact hX.1.1
  have h₁ : follows K Z (Ico 0 T) := by
    refine follows_translate (s := 0) (I := Ico 0 T) (X := X) hX.motion
      (fun u hu => by simpa only [add_zero] using hu) ?_
    intro u hu
    simp [Z,hu.2]
  have h₂ : follows K Z (Ioo s (s+δ)) := by
    have hm : MapsTo (fun t => t + -s) (Ioo s (s+δ)) (Ico 0 δ) :=
      fun u hu => ⟨by linarith [hu.1],by linarith [hu.2]⟩
    refine follows_translate (X := Y) hY hm ?_
    intro u hu
    by_cases h : u < T
    · have he := motionAgreement hg hw hY (by simpa [W] using hx.symm)
        (by simpa [W] using hv.symm) (u + -s)
        ⟨(hm hu).1,by linarith⟩ (hm hu)
      simpa [Z,h,W] using he
    · simp [Z,h,sub_eq_add_neg]
  have hz : follows K Z (Ico 0 (s+δ)) := by
    apply follows_local
    intro u hu
    by_cases h : u < T
    · refine ⟨Ico 0 T,?_,⟨hu.1,h⟩,h₁⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
        with v hv hv' using ⟨hv.1,hv'⟩
    · have ha := hs.2.trans_le (le_of_not_gt h)
      exact ⟨Ioo s (s+δ),mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hu.2),⟨ha,hu.2⟩,h₂⟩
  exact ⟨s+δ,⟨h0.trans ht,Z,⟨hi,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1⟩,hz.2.2.2.2⟩,ht⟩

end ColdSheet.Three
