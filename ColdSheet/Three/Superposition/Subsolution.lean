/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Support
import ColdSheet.Three.Superposition.Mollify
import ColdSheet.Three.Superposition.Upper

/-! Mollify the dynamic programming inequality on a shrinking interior strip. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff
namespace ColdSheet.Three.Weak.SP

variable {L : Cost} {a M R T c ε δ d : ℝ}

lemma segment_near {x z : Z} {s r : ℝ} {v : Ambient}
    (hx : dist x z < d/2) (hs : s * (‖v‖+1) ≤ d/2) (hr : r ∈ Icc x.1 (x.1+s)) :
    dist (r,x.2+(r-x.1) • v) z < d := by
  refine (dist_triangle _ x z).trans_lt ?_
  have hh : r-x.1 ≤ s := by linarith only [hr.2]
  have h₁ : 0 ≤ s := (sub_nonneg.mpr hr.1).trans hh
  have h₂ := mul_nonneg h₁ (norm_nonneg v)
  have h₃ : dist (r,x.2+(r-x.1) • v) x ≤ d/2 := by
    simp only [Prod.dist_eq]
    apply max_le
    · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
      linarith only [hh,hs,h₂]
    change dist (x.2+(r-x.1) • v) x.2 ≤ d/2
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg v),hs,h₁]
  linarith only [h₃,hx]

lemma v_increment (hL : Nice L) (hd : 0 < d) (hδ : d < δ)
    (hu : ∀ z w : Z, dist z w < δ → ∀ v, L z v ≤ L w v + ε)
    (z : Z) (hz : z.1 ∈ Icc d (T-d)) (v : Ambient) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Z, dist x z < d/2 →
      V L T (x + s • ((1:ℝ),v)) ≤ V L T x + s*(L z v+ε) := by
  have hv : 0 < ‖v‖+1 := by positivity
  filter_upwards [Ioc_mem_nhdsGT (div_pos (half_pos hd) hv)] with s hs
  intro x hx
  have hh := (le_div_iff₀ hv).mp hs.2
  have hsd : s ≤ d/2 := by
    linarith only [hh,mul_nonneg hs.1.le (norm_nonneg v)]
  have hx' : dist x.1 z.1 < d/2 := (le_max_left _ (dist x.2 z.2)).trans_lt hx
  rw [Real.dist_eq,abs_lt] at hx'
  have ht : x.1 ∈ Icc 0 T :=
    ⟨by linarith only [hx'.1,hz.1,hd],by linarith only [hx'.2,hz.2,hd]⟩
  have ht' : x.1+s ∈ Icc 0 T :=
    ⟨add_nonneg ht.1 hs.1.le,by linarith only [hx'.2,hz.2,hsd]⟩
  have he : x + s • ((1:ℝ),v) = (x.1+s,x.2+s • v) := by
    ext1 <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one]
  rw [he,v_eq L (z := (x.1+s,x.2+s • v)) ht',v_eq L (z := x) ht]
  exact progress hL ht.1 hs.1.le x.2 v fun r hr =>
    hu _ _ ((segment_near hx hh hr).trans hδ) v

theorem subsolution (hL : Nice L) (hb : Bounds L a M R) (ha : 0 < a)
    (hT : 0 < T) (hl : ∀ γ u, Driven hT γ u → c ≤ Action hT L γ u)
    (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ g, SmoothUpper L T c ε d g := by
  have hv := uniform_V hL hT
  obtain ⟨δ,hδ,hu⟩ := hL.uniform ε he
  obtain ⟨r,hr,hw⟩ := Metric.uniformContinuous_iff.mp hv _ (half_pos he)
  obtain ⟨D,hD,hfar⟩ := V_support hL hb ha hT
  filter_upwards [Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT (half_pos hr)] with d hd hd'
  have hd0 := hd.1
  let φ : ContDiffBump (0 : Z) := ⟨d/4,d/2,by positivity,by linarith only [hd0]⟩
  have hnear (z : Z) : dist (avg φ (V L T) z) (V L T z) ≤ ε/2 := by
    refine avg_near φ hv.continuous (fun x hx => (hw ?_).le)
    change dist x z < d/2 at hx
    linarith only [hx,hd'.2,hr]
  have htime (z : Z) (t : ℝ) (ht : dist z.1 t ≤ 2*d) :
      dist (avg φ (V L T) z) (V L T (t,z.2)) ≤ ε := by
    have hz : dist z (t,z.2) < r := by
      simp only [Prod.dist_eq]
      exact max_lt (show dist z.1 t < r by linarith only [ht,hd'.2]) (by simpa using hr)
    refine (dist_triangle _ (V L T z) _).trans ?_
    linarith only [hnear z,hw hz]
  refine ⟨avg φ (V L T),smooth_avg φ hv.continuous,
    ⟨D+φ.rOut,add_pos hD φ.rOut_pos,fun z hz => avg_far φ hfar hz⟩,?_,?_,?_⟩
  · intro z hz v
    exact avg_direction φ hv.continuous (v_increment hL hd0 hd.2 hu z hz v)
  · intro z hz
    have H := htime z 0 (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hz.1]; exact hz.2)
    rw [v_eq L (z := (0,z.2)) ⟨le_rfl,hT.le⟩,value_zero,Real.dist_eq,sub_zero] at H
    exact (le_abs_self _).trans H
  · intro z hz
    have H := htime z T (by
      rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hz.2)]
      linarith only [hz.1])
    rw [v_eq L (z := (T,z.2)) ⟨hT.le,le_rfl⟩,Real.dist_eq,abs_le] at H
    linarith only [H.1,value_end hT hl z.2]

end ColdSheet.Three.Weak.SP
