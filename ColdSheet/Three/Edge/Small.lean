/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Bump
import ColdSheet.Three.Edge.Term

/-! Small label separations in the signed contact integral. -/
noncomputable section
open MeasureTheory Set Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ φ : Potential} {X Y : Sheet} {w : Window}
  {U : ℝ → Field} {f : ℝ → ℝ} {t ε b B B' L d R τ M : ℝ} {p q : E}

lemma near_rpow {r a : ℝ} (hL : 1 ≤ L) (ha : a ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (h : r ≤ L*d) (hd : 0 < d) : r^a ≤ L*d^a := by
  have hL' := zero_le_one.trans hL
  refine (Real.rpow_le_rpow hr h ha.1).trans ?_
  rw [Real.mul_rpow hL' hd.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hL ha.2) (by positivity)

lemma small_mean (h : LinearData K χ X Y U w f t ε b B B') (hL : 1 ≤ L)
    (hR : 0 ≤ R) {z : ℝ × E} (hz : z.1 ∈ w.interval t) (hr : ‖recover (A Y z.1 z.2)‖ ≤ R)
    (hd : d ∈ Ioc (0:ℝ) 1) (hclose : td z.2 p ≤ L*d) :
    ‖meanTerm Y U f p z‖ ≤ L*R*B*powerWeight w t f d := by
  have hB := h.2.2.1
  have hy := h.2.2.2.2.1
  have ha' := (hy.2.2.2.2.2.2 z.1 hz).1
  have ha : w.α z.1 ∈ Icc (0:ℝ) 1 :=
    ⟨hy.2.2.2.1.le.trans ha'.1, ha'.2.trans (hy.2.2.2.2.1.le.trans (by norm_num))⟩
  have hu := (h.2.2.2.2.2.2.2.1 z.1 hz).1 p z.2
  rw [td_comm] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left (near_rpow hL ha (td_nonneg _ _) hclose hd.1) hB)
  have hh := ((contact _).le_of_opNorm_le (contact_norm hr) _).trans
    (mul_le_mul_of_nonneg_left hv hR)
  rw [meanTerm,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_bound h hd.1.le hd.2 hz)
    (mul_nonneg (mul_nonneg (zero_le_one.trans hL) hR) hB))
  exact le_of_eq (by ring)

lemma profile_on_far {d : ℝ} (hd : 0 < d) (p : E) (z : ℝ × E) (h : d ≤ td z.2 p) :
    profile 1 d χ ε Y p z = |bumpValue χ ε Y p z| := by
  simp only [profile,capped,Real.rpow_one,min_eq_left ((one_le_div hd).mpr h),mul_one]

lemma shift_small_position (h : LinearData K χ X Y U w f t ε b B B') (hL : 1 ≤ L)
    (hR : 0 ≤ R) (hd : 0 < td p q) {z : ℝ × E} (hz : z.1 ∈ w.interval t)
    (hr : ‖recover (A Y z.1 z.2)‖ ≤ R) (hclose : td z.2 p ≤ L*td p q) :
    ‖shiftTerm χ ε Y U f p q z‖ ≤ L*R*B*powerWeight w t f (td p q) *
      (profile 1 (td p q) χ ε Y p z + profile 1 (td p q) χ ε Y q z) := by
  have hB := h.2.2.1
  have hL' := zero_le_one.trans hL
  have hP := powerWeight_nonneg w t f hd.le
  by_cases hf : z ∈ far p q
  · have hd' : 2*td p q < td z.2 p := hf
    have ht := td_triangle z.2 q p
    rw [td_comm q p] at ht
    rw [shiftTerm,indicator_of_mem hf,norm_smul,Real.norm_eq_abs,
      profile_on_far hd p z (by linarith only [hd,hd']),
      profile_on_far hd q z (by linarith only [ht,hd']),mul_comm]
    exact mul_le_mul (small_mean h hL hR hz hr ⟨hd,td_le_one _ _⟩ hclose)
      (abs_sub _ _) (abs_nonneg _) (by positivity)
  rw [shiftTerm,indicator_of_notMem hf,norm_zero]
  exact mul_nonneg (by positivity) (add_nonneg (profile_nonneg hd _ _ _ _ _)
    (profile_nonneg hd _ _ _ _ _))

lemma small_shift_position (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B') (hd : 0 < td p q)
    (hL : 1 ≤ L) (hR : 0 ≤ R)
    (hj : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (hr : ∀ s ∈ w.interval t, ∀ u, ‖recover (A Y s u)‖ ≤ R)
    {C : ℝ} (hp : ∀ v, (∫ z, profile 1 (td p q) χ ε Y v z ∂winMeasure w t) ≤
      C * (1-Real.log (td p q)))
    {a : ℝ} (ha : a ≤ L * td p q) :
    (∫ z in {z : ℝ × E | td z.2 p ≤ a}, ‖shiftTerm χ ε Y U f p q z‖ ∂winMeasure w t) ≤
      2*L*R*C*B*Λ w t f (td p q) := by
  let A := L*R*B*powerWeight w t f (td p q)
  have hB := h.2.2.1
  have hL' := zero_le_one.trans hL
  have hP := powerWeight_nonneg w t f hd.le
  have hA : 0 ≤ A := by unfold A; positivity
  let g (v : E) := profile 1 (td p q) χ ε Y v
  have hg (v) : Integrable (g v) (winMeasure w t) := profile_integrable hχ hε one_pos h.2.2.2.2.1 v _
  have hs : Integrable (fun z => g p z + g q z) (winMeasure w t) := (hg p).add (hg q)
  have hm : MeasurableSet {z : ℝ × E | td z.2 p ≤ a} :=
    measurableSet_le (source_dist_cont p).measurable measurable_const
  rw [← integral_indicator hm]
  refine (integral_mono_ae ((shift_integrable hχ hε h hj p q).norm.indicator hm)
    (hs.const_mul A) ?_).trans ?_
  · filter_upwards [win_ae w t] with z hz
    by_cases he : z ∈ {z : ℝ × E | td z.2 p ≤ a}
    · rw [indicator_of_mem he]
      exact shift_small_position h hL hR hd hz (hr _ hz _) (le_trans he ha)
    rw [indicator_of_notMem he]
    exact mul_nonneg hA (add_nonneg (profile_nonneg hd _ _ _ _ _) (profile_nonneg hd _ _ _ _ _))
  · rw [integral_const_mul,integral_add (hg p) (hg q)]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hp p) (hp q)) hA).trans_eq ?_
    unfold A Λ powerWeight
    ring

end ColdSheet.Three.Geometry
