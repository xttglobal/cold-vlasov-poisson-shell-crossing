/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Axis
import ColdSheet.Three.Geometry.Chord
import ColdSheet.Three.Geometry.Transverse

/-! # Uniform noncollapse of the augmented chord derivative -/
noncomputable section
open Metric Set NormedSpace InnerProductSpace
open scoped InnerProductSpace
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

lemma endpoint_continuous (hτ : 0 < τ) (hi : Inputs X τ) :
    Continuous (A X τ) ∧ Continuous (DV X τ) := by
  obtain ⟨B,_,hB⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  have h := hB τ ⟨hτ.le,le_rfl⟩
  exact ⟨continuous_of_holder (by norm_num) h.1, continuous_of_holder (by norm_num) h.2⟩

lemma chord_transverse (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    {z : Chord} (hz : z ∈ chords) (he : miss (X.x τ) z = 0) :
    ∃ n : E, ‖n‖ = 1 ∧ (∀ u, ⟪n,A X τ (tip z) u⟫_ℝ = 0) ∧
      ⟪n,chord (X.v τ) z⟫_ℝ ≠ 0 := by
  have ⟨hA,hV⟩ := endpoint_continuous hτ hi
  rcases z with ⟨q,r,v⟩
  rcases hz with ⟨_,⟨hr,_⟩,_,hd,hv⟩
  change 0 ≤ r at hr
  change 1/2 ≤ ‖v‖ at hv
  rcases hr.eq_or_lt with h0 | hr
  · subst r
    have htip : tip (q,0,v) = q := by simp [tip]
    have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith only [hv])
    have hAv : A X τ q v = 0 := by
      by_contra hne
      have hp : 0 < miss (X.x τ) (q,0,v) := by
        rw [miss,chord_zero,htip,sub_self,norm_zero,sub_zero]
        exact lt_min (norm_pos_iff.mpr hne)
          (add_pos_of_nonneg_of_pos (td_nonneg _ _) (lt_max_of_lt_right (by norm_num)))
      exact hp.ne' he
    have hj : jac (A X τ q) = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      ((Submodule.ne_bot_iff _).mpr ⟨v,hAv,hv0⟩)
    obtain ⟨n,hn,hN⟩ := unit_normal hj
    obtain ⟨b,hb,h⟩ := normal_speed hτ hc hi
    have hpos := hb.trans_le (h q (NormedSpace.normalize v) n (norm_normalize hv0) hn
      (by rw [NormedSpace.normalize,map_smul,hAv,smul_zero]) hN)
    rw [htip,chord_zero]
    refine ⟨n,hn,hN,fun heq => ?_⟩
    change ⟪n,DV X τ q v⟫_ℝ = 0 at heq
    rw [NormedSpace.normalize,map_smul,real_inner_smul_right,heq,mul_zero,abs_zero] at hpos
    exact lt_irrefl _ hpos
  · let p := tip (q,r,v)
    have hpos : 0 < td p q := lt_of_lt_of_le (half_pos hr) hd
    have hne : proj p ≠ proj q := fun e => hpos.ne' ((td_zero_iff p q).mpr e)
    have hproj : proj (X.x τ p) = proj (X.x τ q) := by
      by_contra hdiff
      have hch : chord (X.x τ) (q,r,v) ≠ 0 := by
        intro h0
        have heq := chord_mul hi.2.2.1 hA (q,r,v)
        rw [h0,smul_zero] at heq
        exact hdiff (congrArg proj (sub_eq_zero.mp heq.symm))
      have ht : 0 < td (X.x τ p) (X.x τ q) :=
        lt_of_le_of_ne (td_nonneg _ _) (fun e => hdiff ((td_zero_iff _ _).mp e.symm))
      have hp : 0 < miss (X.x τ) (q,r,v) := lt_min (norm_pos_iff.mpr hch)
        (add_pos_of_pos_of_nonneg ht (le_max_left _ _))
      exact hp.ne' he
    obtain ⟨k,hk,hf⟩ := fibre hτ hc hi
    obtain ⟨_,_,n,hn,hN,_,hW⟩ := hf p q hne hproj
    refine ⟨n,hn,hN,fun heq => ?_⟩
    have hw := (mul_pos hk hpos).trans_le hW
    rw [show X.v τ p - X.v τ q = r • chord (X.v τ) (q,r,v) from
      (chord_mul hi.2.2.2.1 hV (q,r,v)).symm,real_inner_smul_right,heq,mul_zero] at hw
    exact lt_irrefl _ hw

def test (L : Mat) (W : E) (u : E) (a : ℝ) :=
  ‖L u + a • W‖ + |axis L W u|

lemma test_smul (L : Mat) (W u : E) (a c : ℝ) :
    test L W (c • u) (c * a) = |c| * test L W u a := by
  rw [test,test,map_smul,map_smul,mul_smul,← smul_add,norm_smul,Real.norm_eq_abs,
    smul_eq_mul,abs_mul,mul_add]

lemma test_lower {c : ℝ} {L : Mat} {W : E} (hc : 0 < c)
    (h : ∀ y ∈ sphere (0 : E × ℝ) 1, c ≤ test L W y.1 y.2) (u : E) (a : ℝ) :
    c / 2 * (‖u‖ + |a|) ≤ test L W u a := by
  by_cases hy : (u,a) = (0 : E × ℝ)
  · obtain ⟨hu,ha⟩ := Prod.mk.inj (show (u,a) = (0,0) from hy)
    rw [hu,ha,norm_zero,abs_zero,zero_add,mul_zero]
    exact add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hz := h (NormedSpace.normalize (u,a)) (by rwa [mem_sphere,dist_zero_right,norm_normalize_eq_one_iff])
  change c ≤ test L W (‖(u,a)‖⁻¹ • u) (‖(u,a)‖⁻¹ * a) at hz
  have hp := norm_pos_iff.mpr hy
  rw [test_smul,abs_of_pos (inv_pos.mpr hp),le_inv_mul_iff₀ hp] at hz
  refine le_trans ?_ hz
  rw [Prod.norm_def,Real.norm_eq_abs]
  have hh := add_le_add (le_max_left ‖u‖ |a|) (le_max_right ‖u‖ |a|)
  linarith only [mul_le_mul_of_nonneg_left hh hc.le]

theorem uniform_test (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ chords, miss (X.x τ) z ≤ δ → ∀ u a,
      δ * (‖u‖ + |a|) ≤ test (A X τ (tip z)) (chord (X.v τ) z) u a := by
  have ⟨hA,hV⟩ := endpoint_continuous hτ hi
  let g (z : Chord × (E × ℝ)) := miss (X.x τ) z.1 +
    test (A X τ (tip z.1)) (chord (X.v τ) z.1) z.2.1 z.2.2
  have hL := (hA.comp continuous_tip).comp (continuous_fst (Y := E × ℝ))
  have hW := (continuous_chord hV).comp (continuous_fst (Y := E × ℝ))
  have hg : Continuous g := ((continuous_miss hi.2.2.1 hA).comp continuous_fst).add
    (((hL.clm_apply continuous_snd.fst).add (continuous_snd.snd.smul hW)).norm.add
      (((continuous_axis.comp (hL.prodMk hW)).clm_apply continuous_snd.fst).abs))
  obtain ⟨c,hc0,hfall⟩ := endpoint_fall hτ hc hi
  have hpos (z : Chord × (E × ℝ)) (hz : z ∈ chords ×ˢ sphere (0 : E × ℝ) 1) : 0 < g z := by
    have hs := hz.2
    rw [mem_sphere,dist_zero_right] at hs
    have hm := miss_nonneg (X.x τ) z.1
    by_contra! hbad
    unfold g test at hbad
    have h1 := norm_nonneg (A X τ (tip z.1) z.2.1 + z.2.2 • chord (X.v τ) z.1)
    have h2 := abs_nonneg (axis (A X τ (tip z.1)) (chord (X.v τ) z.1) z.2.1)
    obtain ⟨n,hn,hN,hW'⟩ := chord_transverse hτ hc hi hz.1 (by linarith only [hm,hbad,h1,h2])
    have hneg := (hfall _ (singular_of_normal _ hn hN)).trans_lt (neg_neg_of_pos hc0)
    obtain ⟨hu,ha⟩ := axis_inj (u := z.2.1) (a := z.2.2) hn hN hW' hneg.ne
      (norm_eq_zero.mp (by linarith only [hm,hbad,h1,h2]))
      (abs_eq_zero.mp (by linarith only [hm,hbad,h1,h2]))
    rw [Prod.norm_def,hu,ha,norm_zero,norm_zero,max_self] at hs
    exact zero_ne_one hs
  obtain ⟨b,hb,hg'⟩ := (compact_chords.prod (isCompact_sphere (0 : E × ℝ) 1)).exists_forall_le'
    hg.continuousOn hpos
  refine ⟨b/2/2,half_pos (half_pos hb),fun z hz he => test_lower (half_pos hb) ?_⟩
  intro y hy
  have hh := hg' (z,y) ⟨hz,hy⟩
  simp only [g] at hh
  linarith only [hh,he,hb]

end ColdSheet.Three.Geometry
