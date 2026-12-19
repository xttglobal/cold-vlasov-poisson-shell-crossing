/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.CoordinateChart
import ColdSheet.Three.Geometry.Annulus

/-! # Fixed label charts for the four-dimensional contact map

A single coordinate of the source label completes the three space-time
image coordinates. The choice depends only on the centre of a label patch,
even for observations arbitrarily close to that patch. -/
noncomputable section
open Set Metric NormedSpace
open scoped InnerProductSpace
namespace ColdSheet.Three.Geometry.Paired

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

def gauge (i : Fin 3) (L : Mat) (W : E) (u : E) (a : ℝ) :=
  ‖L u + a • W‖ + |u i|

lemma gauge_bound {i : Fin 3} {L : Mat} {W : E} {c : ℝ} (hc : 0 < c)
    (h : ∀ y ∈ sphere (0 : E × ℝ) 1, c ≤ gauge i L W y.1 y.2) (u : E) (a : ℝ) :
    c/2 * (‖u‖ + |a|) ≤ gauge i L W u a := by
  by_cases hy : (u,a) = (0 : E × ℝ)
  · obtain ⟨hu,ha⟩ := Prod.mk.inj (show (u,a) = (0,0) from hy)
    rw [hu,ha,norm_zero,abs_zero,zero_add,mul_zero]
    exact add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hz := h (NormedSpace.normalize (u,a)) (by rwa [mem_sphere,dist_zero_right,norm_normalize_eq_one_iff])
  have hp := norm_pos_iff.mpr hy
  change c ≤ gauge i L W (‖(u,a)‖⁻¹ • u) (‖(u,a)‖⁻¹ * a) at hz
  rw [gauge,map_smul,mul_smul,← smul_add,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),PiLp.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos (inv_pos.mpr hp),← mul_add,le_inv_mul_iff₀ hp] at hz
  refine le_trans ?_ hz
  rw [Prod.norm_def,Real.norm_eq_abs]
  have hh := add_le_add (le_max_left ‖u‖ |a|) (le_max_right ‖u‖ |a|)
  linarith only [mul_le_mul_of_nonneg_left hh hc.le]

lemma patch_gauge (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (o : E) : ∃ (i : Fin 3) (c : ℝ), 0 < c ∧ ∀ z ∈ chords,
      miss (X.x τ) z ≤ c → td (tip z) o ≤ c → ∀ u a,
      c * (‖u‖ + |a|) ≤ gauge i (A X τ o) (chord (X.v τ) z) u a := by
  obtain ⟨i,hinj⟩ := coordinate_injective (endpoint_rank hτ hc hi o)
  have ⟨hA,hV⟩ := endpoint_continuous hτ hi
  let G (z : Chord × (E × ℝ)) := miss (X.x τ) z.1 + td (tip z.1) o +
    gauge i (A X τ o) (chord (X.v τ) z.1) z.2.1 z.2.2
  have hW := (continuous_chord hV).comp (continuous_fst (Y := E × ℝ))
  have ht : Continuous (fun z : Chord => td (tip z) o) :=
    continuousOn_univ.mp (cont_td continuous_tip.continuousOn (continuousOn_const (c := o)))
  have hG : Continuous G := (((continuous_miss hi.2.2.1 hA).comp continuous_fst).add
    (ht.comp continuous_fst)).add
    ((((A X τ o).continuous.comp continuous_snd.fst).add (continuous_snd.snd.smul hW)).norm.add
      (((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp continuous_snd.fst).abs))
  have hp (z : Chord × (E × ℝ)) (hz : z ∈ chords ×ˢ sphere (0 : E × ℝ) 1) : 0 < G z := by
    have hn := hz.2
    rw [mem_sphere,dist_zero_right] at hn
    have hm := miss_nonneg (X.x τ) z.1
    have hd := td_nonneg (tip z.1) o
    by_contra! hb
    unfold G gauge at hb
    have hv := norm_nonneg (A X τ o z.2.1 + z.2.2 • chord (X.v τ) z.1)
    have hi' := abs_nonneg (z.2.1 i)
    obtain ⟨n,_,hN,hW'⟩ := chord_transverse hτ hc hi hz.1 (by linarith only [hm,hd,hb,hv,hi'])
    have he : A X τ (tip z.1) = A X τ o :=
      lift_deriv (endpoint_periodic hτ hc hi).1 _ _
        ((td_zero_iff _ _).mp (by linarith only [hm,hd,hb,hv,hi']))
    rw [he] at hN
    have hzero : A X τ o z.2.1 + z.2.2 • chord (X.v τ) z.1 = 0 :=
      norm_eq_zero.mp (by linarith only [hm,hd,hb,hv,hi'])
    have htest := congrArg (fun x => ⟪n,x⟫_ℝ) hzero
    simp only [inner_add_right,hN,zero_add,real_inner_smul_right,inner_zero_right] at htest
    have ha := (mul_eq_zero.mp htest).resolve_right hW'
    rw [ha,zero_smul,add_zero] at hzero
    have hu := hinj z.2.1 (abs_eq_zero.mp (by linarith only [hm,hd,hb,hv,hi'])) hzero
    rw [Prod.norm_def,hu,ha,norm_zero,norm_zero,max_self] at hn
    exact zero_ne_one hn
  obtain ⟨b,hb,hmin⟩ := (compact_chords.prod (isCompact_sphere (0 : E × ℝ) 1)).exists_forall_le'
    hG.continuousOn hp
  refine ⟨i,b/2/2,half_pos (half_pos hb),fun z hz he hd => gauge_bound (half_pos hb) ?_⟩
  intro y hy
  have hh := hmin (z,y) ⟨hz,hy⟩
  simp only [G] at hh
  linarith only [hh,he,hd]

def velocity (X : Sheet) (τ : ℝ) (u p : E) : E :=
  (td u p)⁻¹ • (X.v τ u - X.v τ p)

lemma chart_rank (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (o : E) : ∃ (i : Fin 3) (c : ℝ), 0 < c ∧ ∀ u p,
      0 < td u p → td (X.x τ u) (X.x τ p) ≤ c * td u p → td u o ≤ c → ∀ v a,
      c * (‖v‖ + |a|) ≤ gauge i (A X τ o) (velocity X τ u p) v a := by
  obtain ⟨i,c,hc',hg⟩ := patch_gauge hτ hc hi o
  refine ⟨i,c,hc',?_⟩
  intro u p hr hgap ho
  let q := rep (proj p)
  let v := nearLift q u
  have hq : proj q = proj p := proj_rep _
  have hv : proj v = proj u := proj_nearLift _ _
  have he : td v q = td u p := by rw [td,hv,hq]; rfl
  have hn : ‖v-q‖ = td u p := by rw [show v = nearLift q u from rfl,norm_nearLift,td,hq]; rfl
  obtain ⟨e,hz,hzv⟩ := chord_at (rep_mem (proj p)) hr (td_le_one u p)
    ((half_le_self hr.le).trans he.ge) hn.le
  let z : Chord := (q,td u p,e)
  have htip : tip z = v := hzv
  obtain ⟨hx,hV⟩ := endpoint_periodic hτ hc hi
  have hm : miss (X.x τ) z ≤ c := by
    refine miss_le hi.2.2.1 (endpoint_continuous hτ hi).1 hc'.le hr (td_le_one u p) ?_
    change td (X.x τ (tip z)) (X.x τ q) ≤ c * td u p
    rw [htip,td,lift_td_eq hx hv,lift_td_eq hx hq]
    exact hgap
  have hd : td (tip z) o ≤ c := by rw [htip,td,hv]; exact ho
  have hw : velocity X τ u p = chord (X.v τ) z := by
    have h := chord_mul hi.2.2.2.1 (endpoint_continuous hτ hi).2 z
    change td u p • chord (X.v τ) z = X.v τ (tip z) - X.v τ q at h
    rw [htip,hV _ _ hv,hV _ _ hq] at h
    rw [velocity,← h,inv_smul_smul₀ hr.ne']
  rw [hw]
  exact hg z hz hm hd

end ColdSheet.Three.Geometry.Paired
