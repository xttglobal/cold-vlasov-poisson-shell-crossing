/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.BootstrapCut

/-! # Strict improvement of the crossing Hölder bound

We start with a sheet-dependent mixed increment bound. At each step,
the linear estimate halves the current bound and the free velocity
contributes at most one eighth of the window budget. Iterating removes
the sheet-dependent constant. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three.Early
open Sheet

variable {Γ χ φ : Potential} {K : Field} {R Y : Sheet} {w : Window}
  {u T ε C σ B : ℝ}

lemma Mixed.mono {B' : ℝ} (h : Mixed Y w u B) (hb : B ≤ B') : Mixed Y w u B' :=
  fun s hs r hr p q => (h s hs r hr p q).trans
    (mul_le_mul_of_nonneg_right hb (gain_nonneg (td_nonneg _ _) (td_le_one _ _)))

lemma mixed_absorb (hB : 0 < w.BStar) (hfinite : ∃ M : ℝ, 0 ≤ M ∧ Mixed Y w u M)
    (hstep : ∀ B : ℝ, w.BStar ≤ B → Mixed Y w u B → Mixed Y w u (B/2+w.BStar/8)) :
    Mixed Y w u (w.BStar/2+w.BStar/8) := by
  obtain ⟨M,hM,hm⟩ := hfinite
  have hn : ∀ n : ℕ, Mixed Y w u (w.BStar+M*(1/2:ℝ)^n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      exact hm.mono (le_add_of_nonneg_left hB.le)
    | succ n ih =>
      refine (hstep _ (le_add_of_nonneg_right (by positivity)) ih).mono ?_
      rw [pow_succ]
      linarith only [hB]
  apply hstep _ le_rfl
  intro t ht r hr p q
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have hbound := ge_of_tendsto'
    (((hlim.const_mul M).const_add w.BStar).mul_const (gain (w.α t) (t-r) (td p q)))
    (fun n => hn n t ht r hr p q)
  simpa only [mul_zero,add_zero] using hbound

lemma mixed_step (hm : MapClass R Y w u) (hB : 0 < w.BStar) (h1 : u-w.start ≤ 1)
    (hV : HolderBound (DV Y w.start) w.aMax (w.BStar/8))
    (hrem : ∀ t ∈ w.interval u, ∀ r ∈ w.interval t, ∀ p q,
      ‖remainder Y w t r p q‖ ≤ B/2 * gain (w.α t) (t-r) (td p q)) :
    Mixed Y w u (B/2+w.BStar/8) := by
  intro t ht r hr p q
  have ht' : t-r ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hr.2,(sub_le_sub ht.2 hr.1).trans h1⟩
  have ha := (hm.2.2.2.2.2.2 t ht).1
  have ha' := hm.2.2.2.1.le.trans ha.1
  have hg := gain_free ht' ⟨td_nonneg p q,td_le_one p q⟩ ha' ha.2
  rw [add_mul]
  refine (norm_le_norm_sub_add _ ((t-r) • (DV Y w.start p - DV Y w.start q))).trans
    (add_le_add (hrem t ht r hr p q) ?_)
  rw [norm_smul,Real.norm_of_nonneg ht'.1]
  refine (mul_le_mul_of_nonneg_left (hV p q) ht'.1).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

lemma mixed_spatial (hm : MapClass R Y w u) (hB : 0 < w.BStar)
    (hA : HolderBound (A Y w.start) w.aMax (w.BStar/8))
    (hmi : Mixed Y w u (w.BStar/2+w.BStar/8)) (t) (ht : t ∈ w.interval u) :
    HolderBound (A Y t) (w.α t) (3*w.BStar/4) := by
  intro p q
  have ha := (hm.2.2.2.2.2.2 t ht).1
  have ha' := hm.2.2.2.1.le.trans ha.1
  have h0 := Real.rpow_nonneg (td_nonneg p q) (w.α t)
  have hle := Real.rpow_le_rpow_of_exponent_ge' (td_nonneg p q) (td_le_one p q) ha' ha.2
  have hh := hmi t ht w.start (left_mem_Icc.mpr ht.1) p q
  have hg : gain (w.α t) (t-w.start) (td p q) ≤ td p q ^ w.α t :=
    mul_le_of_le_one_right h0 (min_le_left _ _)
  refine (norm_le_norm_sub_add _ (A Y w.start p - A Y w.start q)).trans
    ((add_le_add (hh.trans (mul_le_mul_of_nonneg_left hg (by positivity)))
      ((hA p q).trans (mul_le_mul_of_nonneg_left hle (by positivity)))).trans_eq ?_)
  ring

theorem bootstrap_holder (hg : IsGreen Γ K) (hχ : Mollifier χ) (he : ε ∈ Ioc (0:ℝ) 1)
    (hs : 0 ≤ w.start) (hT : 0 < T) (hu : u ≤ T)
    (hy : SoftSheet K χ ε φ Y T) (hm : MapClass R Y w u)
    (hB : 0 < w.BStar) (hC : 0 ≤ C) (ha : w.aMax ≤ 1/4) (hσ : 20*C*σ ≤ 1)
    (h1 : u-w.start ≤ 1) (hshort : (u-w.start)^(1/4:ℝ) ≤ σ)
    (hslope : ∀ t ∈ w.interval u, ∀ z ∈ w.interval t,
      cut t w.start z ≤ σ * (w.α z - w.α t))
    (hlin : LinearEstimate K χ R w ε C)
    (hA : HolderBound (A Y w.start) w.aMax (w.BStar/8))
    (hV : HolderBound (DV Y w.start) w.aMax (w.BStar/8)) :
    ∀ t ∈ w.interval u, HolderBound (A Y t) (w.α t) (3*w.BStar/4) := by
  refine mixed_spatial hm hB hA (mixed_absorb hB (finite_mixed hT hy hs hu hm h1) ?_)
  intro B hB' hmi
  apply mixed_step hm hB h1 hV
  intro t ht r hr p q
  exact remainder_estimate hg hχ he hs hT hu hy hm (hB.trans_le hB') hB' hC ha hσ
    h1 hshort hslope hlin hmi ht hr p q

end ColdSheet.Three.Early
