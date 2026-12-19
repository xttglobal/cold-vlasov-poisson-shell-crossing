/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Unique
import ColdSheet.Three.Sheet.WindowData
import ColdSheet.Three.Sheet.Consistency

/-! # Sheet uniqueness from the local geometry and Proposition 6
Use a common auxiliary softening for both unsoftened solutions, take a
directional derivative on the segment, and send the auxiliary scale to zero.
The weights extend back to the start of the charts. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

variable {Γ χ φ : Potential} {K : Field} {Z X Y : Sheet} {w : Window} {s u t r : ℝ}

@[simp] theorem mix_zero (X Y : Sheet) : mix X Y 0 = X := by
  cases X
  simp [mix]

@[simp] theorem mix_one (X Y : Sheet) : mix X Y 1 = Y := by
  cases Y
  simp [mix,add_sub_cancel]

theorem far_of_linear (hg : IsGreen Γ K) (hχ : Mollifier χ) (hsoft : SoftBounds K χ)
    (hXeq : SheetEq K X (w.interval u)) (hYeq : SheetEq K Y (w.interval u))
    (hs : w.start ≤ s) (he : ∀ z ∈ Icc w.start s, Y.x z = X.x z)
    (hv : Y.v w.start = X.v w.start)
    (hmap : ∀ l ∈ Icc (0 : ℝ) 1, MapClass Z (mix X Y l) w u)
    (hsize : ∀ q, Integrable (invSq X q) (windowMeasure (w.interval u)) ∧
      Integrable (invSq Y q) (windowMeasure (w.interval u)))
    {C σ : ℝ} (hC : 0 ≤ C) (ha : w.aMax ≤ 1/4) (hc : 20 * C * σ ≤ 1)
    (h1 : u-s ≤ 1) (hshort : (u-s) ^ (1/4 : ℝ) ≤ σ)
    (hslope : ∀ t ∈ Icc s u, ∀ z ∈ w.interval t, cut t s z ≤ σ * (w.α z - w.α t))
    (hlin : ∀ᶠ ε in 𝓝[>] (0:ℝ), LinearEstimate K χ Z w ε C) :
    Far X Y w.α s u := by
  have hX : MapClass Z X w u := by simpa only [mix_zero] using hmap 0 ⟨le_rfl,zero_le_one⟩
  have hY : MapClass Z Y w u := by simpa only [mix_one] using hmap 1 ⟨zero_le_one,le_rfl⟩
  intro b hb hbnd t ht r hr p q hd hpq
  have ht' : t ∈ w.interval u := ⟨hs.trans ht.1,ht.2⟩
  have hr' : r ∈ w.interval t := ⟨hs.trans hr.1,hr.2⟩
  have hsub : w.interval t ⊆ w.interval u := Icc_subset_Icc_right ht.2
  have hμ : windowMeasure (w.interval t) ≤ windowMeasure (w.interval u) :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hXt := (mapClass_mono hX ht').2.1
  have hYt := (mapClass_mono hY ht').2.1
  have hx (i : E) := consistency hg hχ hsoft hXt
    (fun z => ae_restrict_of_ae_restrict_of_subset hsub (hXeq z)) hr' i ((hsize i).1.mono_measure hμ)
  have hy (i : E) := consistency hg hχ hsoft hYt
    (fun z => ae_restrict_of_ae_restrict_of_subset hsub (hYeq z)) hr' i ((hsize i).2.mono_measure hμ)
  have hlim := ((hy p).sub (hy q)).sub ((hx p).sub (hx q))
  have hsim : (Y.x t p - ((t-r) • Y.v w.start p + Y.x r p) -
        (Y.x t q - ((t-r) • Y.v w.start q + Y.x r q))) -
      (X.x t p - ((t-r) • X.v w.start p + X.x r p) -
        (X.x t q - ((t-r) • X.v w.start q + X.x r q))) =
      pair X Y t p q - pair X Y r p q := by
    rw [hv,pair,pair]
    abel
  rw [hsim] at hlim
  apply le_of_tendsto hlim.norm
  filter_upwards [hlin,self_mem_nhdsWithin] with ε hε hε0
  let L := softened K χ ε
  let G := fun l => weighted L (mix X Y l) (w.interval t) (cut t r) p -
    weighted L (mix X Y l) (w.interval t) (cut t r) q
  let V := fun l => linearForce L (mix X Y l) (Y.x-X.x) w t (cut t r)
  have hder : ∀ l ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt G (V l p - V l q) (Icc 0 1) l := by
    intro l _
    have h := weighted_deriv hXt hYt (hsoft.1 ε hε0) (cut_lip t r).continuous
    exact ((h p l).sub (h q l)).hasDerivWithinAt
  have hb' : ‖G 1 - G 0‖ ≤ b/2 * gain (w.α t) (t-r) (td p q) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01' hder
    intro l hl
    have hl' := Ico_subset_Icc_self hl
    have hdata := mix_linearData (χ := χ) hl' hε0 hX hY (hmap l hl') hXeq hYeq hs he ht hr hb hbnd
    have hh := sub_le_sub ht.2 hr.1
    refine linear_cut hε hdata hC ha hc hr.2 (hh.trans h1)
      ((Real.rpow_le_rpow (sub_nonneg.mpr hr.2) hh (by norm_num : (0:ℝ) ≤ 1/4)).trans hshort)
      ?_ hd hpq
    intro z hz
    exact (min_le_min le_rfl (sub_le_sub_left hr.1 _)).trans (hslope t ht z hz)
  simp only [G,mix_one,mix_zero,L] at hb'
  exact hb'

/-- The local chart estimates supply, in the application to Theorem A:
obtain compatible windows for two sheets while their initial segments agree,
the inverse-square integrability on those windows and the uniform linear
estimate at all sufficiently small auxiliary scales. -/
theorem unique_of_linear {T η : ℝ} (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hsoft : SoftBounds K χ) (hX : RegularSheet K φ X T)
    (hOsc : Oscillation X (tStar K φ) T η)
    (hwin : ∀ U : ℝ, 0 ≤ U → U ≤ T → ∀ Y, RegularSheet K φ Y U →
      Oscillation Y (tStar K φ) U η → ∀ s ∈ Ico 0 U, (∀ t ∈ Icc 0 s, Y.x t = X.x t) →
      ∀ᶠ u in 𝓝[>] s, ∃ (Z : Sheet) (w : Window) (C σ : ℝ),
        w.start ∈ Icc 0 s ∧ (∀ l ∈ Icc (0 : ℝ) 1, MapClass Z (mix X Y l) w u) ∧
        (∀ q, Integrable (invSq X q) (windowMeasure (w.interval u)) ∧
          Integrable (invSq Y q) (windowMeasure (w.interval u))) ∧
        0 ≤ C ∧ w.aMax ≤ 1/4 ∧ 20 * C * σ ≤ 1 ∧ (u-s) ^ (1/4 : ℝ) ≤ σ ∧
        (∀ t ∈ Icc s u, ∀ z ∈ w.interval t, cut t s z ≤ σ * (w.α z - w.α t)) ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), LinearEstimate K χ Z w ε C) :
    SheetUnique K φ X T η := by
  refine unique_of_far hX hOsc ?_
  intro U hU hUT Y hY hOY s hs he
  filter_upwards [hwin U hU hUT Y hY hOY s hs he,
    nhdsWithin_le_nhds (gt_mem_nhds hs.2), nhdsWithin_le_nhds (gt_mem_nhds (lt_add_one s))]
    with u hu huU hu1
  obtain ⟨Z,w,C,σ,hw,hmix,hsize,hC,ha,hc,hshort,hslope,hlin⟩ := hu
  have hsub : w.interval u ⊆ Icc 0 U := Icc_subset_Icc hw.1 (le_of_lt huU)
  have hpair : ∀ t ∈ Icc 0 s, ∀ p q, pair X Y t p q = 0 :=
    fun t ht p q => by rw [pair,he t ht,sub_self]
  have hv := (agree_of_pair hX hY ⟨hs.1,hs.2.le.trans hUT⟩ ⟨hs.1,hs.2.le⟩ hpair w.start hw).2
  refine ⟨w.α,?_,far_of_linear hg hχ hsoft
    (fun q => ae_restrict_of_ae_restrict_of_subset (hsub.trans (Icc_subset_Icc_right hUT)) (hX.2.2.2 q))
    (fun q => ae_restrict_of_ae_restrict_of_subset hsub (hY.2.2.2 q))
    hw.2 (fun z hz => he z ⟨hw.1.trans hz.1,hz.2⟩) hv hmix hsize hC ha hc
    (sub_le_iff_le_add'.mpr (le_of_lt hu1)) hshort hslope hlin⟩
  intro t ht
  have hm := hmix 0 ⟨le_rfl,zero_le_one⟩
  have hat := (hm.2.2.2.2.2.2 t ⟨hw.2.trans ht.1,ht.2⟩).1
  exact ⟨hm.2.2.2.1.le.trans hat.1, hat.2.trans (ha.trans (by norm_num))⟩

end ColdSheet.Three.Sheet
