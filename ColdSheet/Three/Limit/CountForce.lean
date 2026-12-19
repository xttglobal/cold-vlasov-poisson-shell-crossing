/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Annuli
import ColdSheet.Three.Limit.Vitali
import ColdSheet.Three.Limit.Rate
import ColdSheet.Three.Geometry.Distance
import ColdSheet.Three.Kernel.Bounds

/-! # One space-time estimate for the limiting force and the lattice -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace ColdSheet.Three.Limit

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

lemma square_uniform {D C : ℝ} {e : ℕ → ℝ} {d : ℕ → α → ℝ} {f : ℕ → α → E}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (he : ∀ n, 0 < e n)
    (hd : ∀ n, Measurable (d n)) (hd0 : ∀ n z, 0 ≤ d n z)
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n z, ‖f n z‖ ≤ C / (e n + d n z)^2)
    (hc : ∀ n j, μ.real (region (d n) j) ≤ D * ((j:ℝ)+1) * scale j ^ 3) :
    UniformIntegrable f 1 μ := by
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hf n).aestronglyMeasurable)
  intro a ha
  obtain ⟨j,hj⟩ := ((tailCost_zero D C).eventually (gt_mem_nhds ha)).exists
  let M := (C / scale j ^ 2 + 1).toNNReal
  refine ⟨M,fun n => ?_⟩
  have hi : Integrable (f n) μ := by
    refine Integrable.of_bound (hf n).aestronglyMeasurable (C / e n ^ 2) ?_
    exact Eventually.of_forall fun z => (hb n z).trans
      (div_le_div_of_nonneg_left hC (pow_pos (he n) _)
        (pow_le_pow_left₀ (he n).le (le_add_of_nonneg_right (hd0 n z)) _))
  let S := {z | M ≤ ‖f n z‖₊}
  have hm : MeasurableSet S := measurableSet_le measurable_const (hf n).nnnorm
  have hsub : S ⊆ region (d n) j := by
    intro z hz
    change d n z ≤ scale j
    by_contra! h
    have hu := (hb n z).trans (div_le_div_of_nonneg_left hC (pow_pos (scale_pos j) 2)
      (pow_le_pow_left₀ (scale_pos j).le (h.le.trans (le_add_of_nonneg_left (he n).le)) _))
    have hl : C / scale j ^ 2 + 1 ≤ ‖f n z‖ :=
      (Real.le_coe_toNNReal _).trans (show (M:ℝ) ≤ ↑‖f n z‖₊ from NNReal.coe_le_coe.mpr hz)
    linarith only [hl,hu]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hm, eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hi.restrict]
  refine ENNReal.ofReal_le_ofReal ((setIntegral_mono_set hi.norm.integrableOn
    (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE).trans ?_)
  exact (square_tail (hd n) (hd0 n) hD hC (he n) hi.norm (hb n) (hc n) j).trans hj.le
end

variable {K : Field} {χ φ : Potential} {X : Sheet} {T D ε : ℝ}

def separation (X : Sheet) (T : ℝ) (q : E) (z : ℝ × E) : ℝ :=
  td (X.x (clampTime T z.1) q) (X.x (clampTime T z.1) z.2)

lemma separation_continuous (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T)) (q : E) :
    Continuous (separation X T q) := by
  have hx := continuous_on_clamp hT (regularity_continuousOn_x hr)
  have hq : Continuous (fun z : ℝ × E => (z.1,q)) := continuous_fst.prodMk continuous_const
  have hu : Continuous (fun z : ℝ × E => proj (X.x (clampTime T z.1) q)) :=
    continuous_proj.comp (hx.comp hq)
  have hv : Continuous (fun z : ℝ × E => proj (X.x (clampTime T z.1) z.2)) :=
    continuous_proj.comp hx
  unfold separation td torusDist
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => ?_)
  exact (((continuous_apply i).comp hu).dist ((continuous_apply i).comp hv)).pow 2

lemma separation_count (hc : BallCount X (Icc 0 T) D) (q : E) (j : ℕ) :
    (labelsTime T).real (region (separation X T q) j) ≤ D * ((j:ℝ)+1) * scale j ^ 3 := by
  refine le_trans (le_of_eq ?_) (hc q j)
  apply congrArg ENNReal.toReal
  apply measure_congr
  have ht : ∀ᵐ z ∂labelsTime T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with z hz
  change (separation X T q z ≤ scale j) = (td (X.x z.1 q) (X.x z.1 z.2) ≤ scale j)
  rw [separation,clamp_eq hz]

lemma td_sub (x y : E) : td (x-y) 0 = td x y := by
  simp only [td,torusDist,proj_sub,proj_zero,Pi.sub_apply,Pi.zero_apply,dist_eq_norm,sub_zero]

theorem pair_uniform {Z : ℕ → Sheet} {e : ℕ → ℝ} (hs : SoftBounds K χ)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (hr : ∀ n, Regularity (Z n) (Icc 0 T))
    (he : ∀ n, e n ∈ Ioc (0:ℝ) 1) (hc : ∀ n, BallCount (Z n) (Icc 0 T) D) (q : E) :
    UniformIntegrable (fun n => pairKernel (softened K χ (e n)) (Z n) q) 1 (labelsTime T) := by
  obtain ⟨C,hC,hb⟩ := hs.2 0
  let f := fun n (z : ℝ × E) =>
    pairKernel (softened K χ (e n)) (Z n) q (clampTime T z.1,z.2)
  have hm (n : ℕ) : Measurable (f n) := by
    have hx := continuous_on_clamp hT (regularity_continuousOn_x (hr n))
    exact ((hs.1 _ (he n).1).continuous.comp
      ((hx.comp (continuous_fst.prodMk continuous_const)).sub hx)).measurable
  have hbound : ∀ n z, ‖f n z‖ ≤ C / (e n + separation (Z n) T q z)^2 := by
    intro n z
    simpa only [f,pairKernel,separation,norm_iteratedFDeriv_zero,td_sub,Nat.add_zero] using
      hb _ (he n) ((Z n).x (clampTime T z.1) q - (Z n).x (clampTime T z.1) z.2)
  refine (square_uniform hD hC.le (fun n => (he n).1)
    (fun n => (separation_continuous hT (hr n) q).measurable)
    (fun _ _ => td_nonneg _ _) hm hbound (fun n => separation_count (hc n) q)).ae_eq ?_
  intro n
  have ht : ∀ᵐ z ∂labelsTime T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with z hz
  simp only [f,clamp_eq hz]

theorem log_square (hD : 0 ≤ D) (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hε : ε ∈ Ioc (0:ℝ) 1) (hc : BallCount X (Icc 0 T) D) (q : E) :
    (∫ t in Icc 0 T, ∫ p, ((ε + td (X.x t q) (X.x t p))^3)⁻¹ ∂dq) ≤
      8*D*(2+(Real.log 2)⁻¹)^2 * (1-Real.log ε)^2 := by
  let g := fun z => ((ε + separation X T q z)^3)⁻¹
  have hd := (separation_continuous hT hr q).measurable
  have hi : Integrable g (labelsTime T) := by
    refine Integrable.of_bound (((measurable_const.add hd).pow_const 3).inv
      (f := fun z => (ε + separation X T q z)^3)).aestronglyMeasurable ((ε^3)⁻¹) ?_
    refine Eventually.of_forall fun z => ?_
    have ha : ε ≤ ε + separation X T q z := le_add_of_nonneg_right (td_nonneg _ _)
    have hn := pow_pos (hε.1.trans_le ha) 3
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    exact one_div_le_one_div_of_le (pow_pos hε.1 _) (pow_le_pow_left₀ hε.1.le ha 3) |>
      (by simpa only [one_div] using ·)
  have h := cube_log hd (fun _ => td_nonneg _ _) (fun _ => td_le_one _ _) hD hε hi
    (fun z => (one_div _).symm.le) (separation_count hc q)
  rw [integral_prod _ hi] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [g,separation,clamp_eq ht]

end ColdSheet.Three.Limit
