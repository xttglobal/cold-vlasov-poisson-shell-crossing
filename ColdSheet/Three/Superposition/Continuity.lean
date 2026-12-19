/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Value

/-! Uniform continuity of the minimum action. Dropping an initial segment costs
at most its length times the lower bound, independently of its velocity. -/
noncomputable section
open MeasureTheory Set Filter Function intervalIntegral
namespace ColdSheet.Three.Weak.SP
variable {L : Cost} {a M R t d T ε δ : ℝ} {x y : Ambient}

lemma shorten (hL : Nice L) (h : Bounds L a M R)
    (hu : ∀ z w : Z, dist z w < δ → ∀ v, L z v ≤ L w v + ε)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hd' : d < δ) (hxy : dist x y < δ) :
    value L (t,x) ≤ value L (t+d,y) + (t*ε+d*M) := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro u
  rw [sub_le_iff_le_add]
  let z : Z := (t+d,y)
  let f := bill L u z
  let w := shift u d
  have he : IntervalIntegrable (fun s => f (s+d)) volume 0 t :=
    (IntervalIntegrable.comp_add_right_iff (f := f) (c := d)).mpr
      (bill_int hL _ _ (add_le_add_left ht d))
  have hi : (∫ r in (0:ℝ)..t, bill L w (t,x) r) ≤
      ∫ r in (0:ℝ)..t, f (r+d) + ε := by
    refine intervalIntegral.integral_mono_on ht (bill_int hL _ _ ht)
      (he.add intervalIntegrable_const) ?_
    intro s _
    apply hu
    apply max_lt
    · change dist s (s+d) < δ
      rw [Real.dist_eq,show s-(s+d) = -d by ring,abs_neg,abs_of_nonneg hd]; exact hd'
    · change dist (arc w (t,x) s) (arc u (t+d,y) (s+d)) < δ
      unfold w arc
      simp only [shift,intervalIntegral.integral_comp_add_right,dist_sub_right]
      exact hxy
  rw [intervalIntegral.integral_add he intervalIntegrable_const,
    intervalIntegral.integral_comp_add_right,zero_add,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero] at hi
  have hs : spent L u z = (∫ r in (0:ℝ)..d, f r) + ∫ r in d..t+d, f r :=
    (integral_add_adjacent_intervals (bill_int hL u z hd)
      (bill_int hL u z (le_add_of_nonneg_left ht))).symm
  have hf : -(d*M) ≤ ∫ r in (0:ℝ)..d, f r := by
    simpa only [sub_zero] using bill_floor hL h u z hd
  refine (value_le (z := (t,x)) hL ht w).trans ?_
  change (∫ r in (0:ℝ)..t, bill L w (t,x) r) ≤ spent L u z + (t*ε+d*M)
  linarith only [hi,hs,hf]

lemma value_dist_ordered (hL : Nice L) (h : Bounds L a M R)
    (hu : ∀ z w : Z, dist z w < δ → ∀ v, L z v ≤ L w v + ε)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hd' : d < δ) (hxy : dist x y < δ) :
    dist (value L (t,x)) (value L (t+d,y)) ≤ t*ε+d*M := by
  have hs := shorten hL h hu ht hd hd' hxy
  have hv := shorten hL h hu ht le_rfl (hd.trans_lt hd') (show dist y x < δ by rwa [dist_comm])
  rw [add_zero,zero_mul,add_zero] at hv
  have hw := progress hL ht hd y 0 (C := M) (fun s _ => by
    simpa using (h.2.2.2.1 (s,y) 0).2)
  rw [smul_zero,add_zero] at hw
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [hs,hv,hw]

lemma small_value_dist (hL : Nice L) (h : Bounds L a M R)
    (hu : ∀ z w : Z, dist z w < δ → ∀ v, L z v ≤ L w v + ε)
    (he : 0 ≤ ε) {z w : Z} (hz : z.1 ∈ Icc 0 T) (hw : w.1 ∈ Icc 0 T)
    (hd : dist z w < δ) :
    dist (value L z) (value L w) ≤ T*ε + dist z w*M := by
  wlog hlo : z.1 ≤ w.1 generalizing z w
  · rw [dist_comm,dist_comm z w]
    exact this hw hz (by rwa [dist_comm]) (le_of_not_ge hlo)
  have h₁ : w.1-z.1 ≤ dist z w := by
    rw [Prod.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact le_max_left _ _
  have h₂ := (le_max_right (dist z.1 w.1) (dist z.2 w.2)).trans_lt hd
  have hh := value_dist_ordered hL h hu hz.1 (sub_nonneg.mpr hlo) (h₁.trans_lt hd) h₂
  rw [show z.1 + (w.1-z.1) = w.1 by abel] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hz.2 he)
    (mul_le_mul_of_nonneg_right h₁ h.2.1))

def clamped (T : ℝ) (z : Z) : Z := (clampTime T z.1,z.2)
def V (L : Cost) (T : ℝ) (z : Z) := value L (clamped T z)

lemma clamped_dist (T : ℝ) (z w : Z) : dist (clamped T z) (clamped T w) ≤ dist z w := by
  simp only [clamped,Prod.dist_eq,clampTime]
  refine max_le_max ?_ le_rfl
  rw [Real.dist_eq,Real.dist_eq]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]; exact abs_nonneg _
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
  rw [sub_self,abs_zero]
  exact abs_nonneg _

lemma v_eq (L : Cost) {z : Z} (hz : z.1 ∈ Icc 0 T) : V L T z = value L z := by
  rw [V,clamped,clamp_eq hz]

theorem uniform_V (hL : Nice L) (hT : 0 < T) : UniformContinuous (V L T) := by
  obtain ⟨a,M,R,h⟩ := hL.bounds
  have hM : 0 < M+1 := add_pos_of_nonneg_of_pos h.2.1 one_pos
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := hL.uniform _ (div_pos (half_pos hε) hT)
  refine ⟨min δ (ε/2/(M+1)),lt_min hδ (div_pos (half_pos hε) hM),?_⟩
  intro z w hzw
  have hd := (clamped_dist T z w).trans_lt hzw
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
  refine (small_value_dist hL h hu (div_pos (half_pos hε) hT).le
    (clamp_mem hT.le z.1) (clamp_mem hT.le w.1) hd₁).trans_lt ?_
  rw [mul_div_cancel₀ _ hT.ne']
  have hh := (lt_div_iff₀ hM).mp hd₂
  linarith only [hh,dist_nonneg (x := clamped T z) (y := clamped T w)]

end ColdSheet.Three.Weak.SP
