/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Integrable

/-! Uniform control of the running cost, independently of velocity. -/
noncomputable section
open MeasureTheory Set Filter Function
namespace ColdSheet.Three.Weak.SP

def UniformBase (L : Cost) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z y : Z, dist z y < δ →
    ∀ v : Ambient, L z v ≤ L y v + ε

theorem Nice.uniform {L : Cost} (h : Nice L) : UniformBase L := by
  induction h with
  | test f hf hs =>
    intro ε hε
    obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuous_iff.mp
      (hs.uniformContinuous_of_continuous hf) ε hε
    refine ⟨δ,hδ,fun z y hz v => ?_⟩
    have ha := hc hz
    rw [Real.dist_eq,abs_lt] at ha
    exact (sub_le_iff_le_add'.mp ha.2.le)
  | error c hc hs =>
    intro ε hε
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
      (hs.uniformContinuous_of_continuous hc) ε hε
    refine ⟨δ,hδ,fun z y hz v => ?_⟩
    have ha := hu (by rwa [dist_comm] : dist y z < δ)
    exact (norm_sub_le_norm_sub_add_norm_sub v (c y) (c z)).trans
      (add_le_add le_rfl (by rw [← dist_eq_norm]; exact ha.le))
  | add _ _ ih jh =>
    intro ε hε
    obtain ⟨δ,hδ,hi⟩ := ih _ (half_pos hε)
    obtain ⟨r,hr,hj⟩ := jh _ (half_pos hε)
    refine ⟨min δ r,lt_min hδ hr,fun z y hz v => ?_⟩
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hz
    simp only [Pi.add_apply]
    linarith only [hi z y ha v,hj z y hb v]
  | smul a ha _ ih =>
    intro ε hε
    rcases ha.eq_or_lt with rfl|ha
    · exact ⟨1,one_pos,fun _ _ _ _ => by simpa using hε.le⟩
    obtain ⟨δ,hδ,hi⟩ := ih _ (div_pos hε ha)
    refine ⟨δ,hδ,fun z y hz v => ?_⟩
    have H := mul_le_mul_of_nonneg_left (hi z y hz v) ha.le
    rw [mul_add,mul_div_cancel₀ _ ha.ne'] at H
    exact H

def Bounds (L : Cost) (a M R : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ M ∧ 0 ≤ R ∧ (∀ z v, a*‖v‖ - M ≤ L z v ∧ L z v ≤ a*‖v‖ + M) ∧
  ∀ z : Z, R < ‖z.2‖ → ∀ v, L z v = a*‖v‖

lemma compact_radius {F : Type*} [NormedAddCommGroup F] {f : Z → F} (hs : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : Z, R < ‖z.2‖ → f z = 0 := by
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨max R 0,le_max_right _ _,fun z hz => ?_⟩
  by_contra hn
  exact (not_le_of_gt hz) ((hR z (subset_tsupport _ hn)).trans (le_max_left _ _))

theorem Nice.bounds {L : Cost} (h : Nice L) : ∃ a M R : ℝ, Bounds L a M R := by
  induction h with
  | test f hf hs =>
    obtain ⟨M,hM,hb⟩ := bounded_compact hf hs
    obtain ⟨R,hR,hr⟩ := compact_radius hs
    refine ⟨0,M,R,le_rfl,hM,hR,fun z v => ?_,fun z hz v => ?_⟩
    · simpa only [Real.norm_eq_abs,abs_le,zero_mul,zero_sub,zero_add] using hb z
    · simpa only [zero_mul] using hr z hz
  | error c hc hs =>
    obtain ⟨M,hM,hb⟩ := bounded_compact hc hs
    obtain ⟨R,hR,hr⟩ := compact_radius hs
    refine ⟨1,M,R,zero_le_one,hM,hR,fun z v => ?_,fun z hz v => ?_⟩
    · rw [one_mul]
      exact ⟨(sub_le_sub_left (hb z) _).trans (norm_sub_norm_le _ _),
        (norm_sub_le _ _).trans (add_le_add le_rfl (hb z))⟩
    · simp only [hr z hz,sub_zero,one_mul]
  | add _ _ ih jh =>
    obtain ⟨a,M,R,ha,hM,hR,hb,hr⟩ := ih
    obtain ⟨a',M',R',ha',hM',hR',hb',hr'⟩ := jh
    refine ⟨a+a',M+M',max R R',add_nonneg ha ha',add_nonneg hM hM',
      hR.trans (le_max_left _ _),fun z v => ?_,fun z hz v => ?_⟩
    · simp only [Pi.add_apply,add_mul]
      constructor <;> linarith only [(hb z v).1,(hb z v).2,(hb' z v).1,(hb' z v).2]
    · simp only [Pi.add_apply,hr z (max_lt_iff.mp hz).1,hr' z (max_lt_iff.mp hz).2,add_mul]
  | smul c hc _ ih =>
    obtain ⟨a,M,R,ha,hM,hR,hb,hr⟩ := ih
    refine ⟨c*a,c*M,R,mul_nonneg hc ha,mul_nonneg hc hM,hR,fun z v => ?_,fun z hz v => ?_⟩
    · simpa only [Pi.smul_apply,smul_eq_mul,mul_sub,mul_add,mul_assoc] using
        And.intro (mul_le_mul_of_nonneg_left (hb z v).1 hc) (mul_le_mul_of_nonneg_left (hb z v).2 hc)
    · simp only [Pi.smul_apply,smul_eq_mul,hr z hz,mul_assoc]

end ColdSheet.Three.Weak.SP
