/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.LinearBound
import ColdSheet.Three.Sheet.Variation

/-! # Inserting the displacement into the linear estimate
The comparison interval may begin after the starting time of the charts.
The displacement vanishes on the preceding part. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

variable {Z X Y : Sheet} {w : Window} {u s t r b : ℝ} {K : Field}

theorem regularity_mono {I J : Set ℝ} (h : Regularity X I) (hsub : J ⊆ I) :
    Regularity X J := by
  obtain ⟨hk,hd,ha,L,hL,hl⟩ := h
  refine ⟨?_, fun t ht => hd t (hsub ht), ha.mono (prod_mono_left hsub), L,hL,?_⟩
  · intro t ht
    obtain ⟨hx,hv,hh⟩ := hk t (hsub ht)
    exact ⟨hx,hv,fun q => (hh q).mono hsub⟩
  · exact fun v hv z hz => hl v (hsub hv) z (hsub hz)

theorem mapClass_mono (h : MapClass Z X w u) (ht : t ∈ w.interval u) :
    MapClass Z X w t := by
  have hsub : w.interval t ⊆ w.interval u := Icc_subset_Icc_right ht.2
  obtain ⟨hu,hk,ha,hlo,hhi,hstart,hb⟩ := h
  refine ⟨⟨ht.1, ht.2.trans hu.2⟩, regularity_mono hk hsub, ha.mono hsub, hlo,hhi,hstart,?_⟩
  intro z hz
  obtain ⟨ha',hpos,hv,hA,hl⟩ := hb z (hsub hz)
  exact ⟨ha',hpos,hv,hA,fun y hy => hl y (hsub hy)⟩

theorem control_bounds (hc : Control X Y w.α s u b) (hb : 0 ≤ b)
    (hs : w.start ≤ s) (he : ∀ z ∈ Icc w.start s, Y.x z = X.x z) (ht : t ∈ Icc s u) :
    ∀ z ∈ w.interval t, HolderBound ((Y.x - X.x) z) (w.α z) b ∧
      ∀ v ∈ Ico w.start z, ∀ p q,
      ‖((Y.x-X.x) z p - (Y.x-X.x) v p) - ((Y.x-X.x) z q - (Y.x-X.x) v q)‖ ≤
        b * Real.sqrt (z-v) * td p q ^ w.α z * (1 - Real.log (td p q)) := by
  have hp (z : ℝ) (hz : z ∈ Icc w.start s) (p q : E) : pair X Y z p q = 0 := by
    rw [pair, he z hz, sub_self]
  have hzs := hp s ⟨hs, le_rfl⟩
  intro z hz
  constructor
  · intro p q
    rw [show (Y.x-X.x) z p - (Y.x-X.x) z q = pair X Y z p q by
      simp only [Pi.sub_apply,pair]; abel]
    rcases le_total z s with h | h
    · rw [hp z ⟨hz.1,h⟩, norm_zero]
      exact mul_nonneg hb (Real.rpow_nonneg (td_nonneg _ _) _)
    · have hd := hc z ⟨h,hz.2.trans ht.2⟩ s ⟨le_rfl,h⟩ p q
      rw [hzs,sub_zero] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.rpow_nonneg (td_nonneg _ _) _) (min_le_left _ _)) hb)
  · intro v hv p q
    have hd := td_nonneg p q
    have hl : 0 ≤ 1 - Real.log (td p q) :=
      sub_nonneg.mpr ((Real.log_nonpos hd (td_le_one p q)).trans zero_le_one)
    have hpow := Real.rpow_nonneg hd (w.α z)
    rw [show ((Y.x-X.x) z p - (Y.x-X.x) v p) - ((Y.x-X.x) z q - (Y.x-X.x) v q) =
      pair X Y z p q - pair X Y v p q by simp only [Pi.sub_apply,pair]; abel]
    rcases le_total z s with h | h
    · rw [hp z ⟨hz.1,h⟩,hp v ⟨hv.1,hv.2.le.trans h⟩, sub_self,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hb (Real.sqrt_nonneg _)) hpow) hl
    have hx : max s v ∈ Icc s z := ⟨le_max_left _ _,max_le h hv.2.le⟩
    have heq : pair X Y v p q = pair X Y (max s v) p q := by
      rcases le_total s v with h' | h'
      · rw [max_eq_right h']
      · rw [max_eq_left h', hp v ⟨hv.1,h'⟩, hzs]
    rw [heq]
    refine (hc z ⟨h,hz.2.trans ht.2⟩ _ hx p q).trans ?_
    calc
      _ ≤ b * (td p q ^ w.α z * (Real.sqrt (z-v) * (1 - Real.log (td p q)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (sub_le_sub_left (le_max_right _ _) _)) hl)) hpow) hb
      _ = _ := by ring

/-- The control needed for a segment of solutions, including solutions
with two different softening parameters. -/
theorem mix_linearData_of_control {χ : Potential} {ε l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (heps : 0 < ε) (hX : MapClass Z X w u) (hY : MapClass Z Y w u)
    (hmix : MapClass Z (mix X Y l) w u)
    (hXeq : ∃ e ∈ Icc (0:ℝ) ε, SheetEq (softened K χ e) X (w.interval u))
    (hYeq : ∃ e ∈ Icc (0:ℝ) ε, SheetEq (softened K χ e) Y (w.interval u))
    (ht : t ∈ w.interval u) (hr : r ∈ w.interval t) (hb : b ∈ Ioc (0:ℝ) 1)
    (hctl : ∀ z ∈ w.interval t, HolderBound ((Y.x - X.x) z) (w.α z) b ∧
      ∀ v ∈ Ico w.start z, ∀ p q,
      ‖((Y.x-X.x) z p - (Y.x-X.x) v p) - ((Y.x-X.x) z q - (Y.x-X.x) v q)‖ ≤
        b * Real.sqrt (z-v) * td p q ^ w.α z * (1-Real.log (td p q))) :
    LinearData K χ Z (mix X Y l) (Y.x-X.x) w (cut t r) t ε b b b := by
  have hsub : w.interval t ⊆ w.interval u := Icc_subset_Icc_right ht.2
  have hm := mapClass_mono hmix ht
  refine ⟨heps,⟨hb.1.le,hb.2⟩,hb.1.le,hb.1.le,hm,?_,?_,hctl,(cut_lip _ _).lipschitzOnWith,?_,?_⟩
  · refine ⟨![X,Y],l,hl,?_,?_⟩
    · intro i
      have hsheet : MapClass Z (![X,Y] i) w u ∧
          ∃ e ∈ Icc (0:ℝ) ε, SheetEq (softened K χ e) (![X,Y] i) (w.interval u) := by
        fin_cases i
        · exact ⟨hX,hXeq⟩
        · exact ⟨hY,hYeq⟩
      obtain ⟨e,he,heq⟩ := hsheet.2
      refine ⟨mapClass_mono hsheet.1 ht, ⟨e,he,?_⟩, ?_⟩
      · exact fun q => ae_restrict_of_ae_restrict_of_subset hsub (heq q)
      intro z hz p q
      have hbound := (hctl z hz).1 p q
      have hsml : ∀ a : ℝ, |a| ≤ 1 →
          ‖a • ((Y.x-X.x) z p - (Y.x-X.x) z q)‖ ≤ b * td p q ^ w.α z := by
        intro a ha
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hbound
      fin_cases i
      · change ‖(X.x z - (mix X Y l).x z) p - (X.x z - (mix X Y l).x z) q‖ ≤ _
        refine le_of_eq_of_le (congrArg norm ?_) (hsml (-l) (by rw [abs_neg, abs_of_nonneg hl.1]; exact hl.2))
        simp only [mix, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        module
      · change ‖(Y.x z - (mix X Y l).x z) p - (Y.x z - (mix X Y l).x z) q‖ ≤ _
        refine le_of_eq_of_le (congrArg norm ?_) (hsml (1-l)
          (by rw [abs_of_nonneg (sub_nonneg.mpr hl.2)]; exact sub_le_self _ hl.1))
        simp only [mix, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        module
    · intro z _
      change X.x z + l • (Y.x z - X.x z) = (1-l) • X.x z + l • Y.x z ∧
        X.v z + l • (Y.v z - X.v z) = (1-l) • X.v z + l • Y.v z
      constructor <;> module
  · exact (regularity_continuousOn_x (mapClass_mono hY ht).2.1).sub
      (regularity_continuousOn_x (mapClass_mono hX ht).2.1)
  · rw [cut,sub_self,min_eq_left (sub_nonneg.mpr hr.2)]
  · refine (weightSup_cut ht.1 hr.2).trans ?_
    have ha := ht.2.trans hX.1.2
    have hb' := hr.1
    unfold Window.start at hb'
    linarith only [ha,hb']

theorem mix_linearData {χ : Potential} {ε l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (heps : 0 < ε)
    (hX : MapClass Z X w u) (hY : MapClass Z Y w u) (hmix : MapClass Z (mix X Y l) w u)
    (hXeq : SheetEq K X (w.interval u)) (hYeq : SheetEq K Y (w.interval u))
    (hs : w.start ≤ s) (he : ∀ z ∈ Icc w.start s, Y.x z = X.x z) (ht : t ∈ Icc s u)
    (hr : r ∈ Icc s t) (hb : b ∈ Ioc (0 : ℝ) 1) (hc : Control X Y w.α s u b) :
    LinearData K χ Z (mix X Y l) (Y.x-X.x) w (cut t r) t ε b b b := by
  refine mix_linearData_of_control hl heps hX hY hmix ⟨0,⟨le_rfl,heps.le⟩,?_⟩
    ⟨0,⟨le_rfl,heps.le⟩,?_⟩ ⟨hs.trans ht.1,ht.2⟩ ⟨hs.trans hr.1,hr.2⟩ hb
    (control_bounds hc hb.1.le hs he ht)
  · simpa [softened] using hXeq
  · simpa [softened] using hYeq

end ColdSheet.Three.Sheet
