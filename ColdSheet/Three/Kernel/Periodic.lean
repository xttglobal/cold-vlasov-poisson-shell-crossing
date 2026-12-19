/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Basic
import ColdSheet.Three.Kernel.Homogeneous

/-! Centered representatives and the regular part of the force. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

/-- A compact set of nearest representatives. No choice at a face is needed. -/
def centered : Set E := {x | td x 0 = ‖x‖}

theorem centered_compact : IsCompact centered := by
  have hc : Continuous (fun x : E => td x 0) := by
    unfold td torusDist
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_proj).dist continuous_const).pow 2)
  refine (isCompact_closedBall (0 : E) 1).of_isClosed_subset
    (isClosed_eq hc continuous_norm) ?_
  intro x hx
  exact mem_closedBall_zero_iff.mpr ((show td x 0 = ‖x‖ from hx).symm.le.trans (td_le_one x 0))

theorem centered_rep (x : E) : ∃ y ∈ centered, proj y = proj x := by
  let y := WithLp.toLp 2 (fun i : Fin 3 => x i - (round (x i) : ℝ))
  have he : proj y = proj x := by
    funext i
    change ((x i - (round (x i) : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
    rw [AddCircle.coe_sub]
    have hzero (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := by
      simpa only [zsmul_eq_mul, mul_one, AddCircle.coe_period, smul_zero] using
        AddCircle.coe_zsmul (1 : ℝ) (n := n) (x := 1)
    rw [hzero, sub_zero]
  refine ⟨y, ?_, he⟩
  change torusDist (proj y) (proj 0) = ‖y‖
  rw [he, proj_zero, EuclideanSpace.norm_eq]
  unfold torusDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
  exact congrArg (· ^ 2) (UnitAddCircle.norm_eq (x := x i))

theorem centered_nhds : centered ∈ 𝓝 (0 : E) := by
  refine mem_of_superset (closedBall_mem_nhds (0 : E) (show (0 : ℝ) < 1 / 2 by norm_num)) ?_
  intro x hx
  change torusDist (proj x) (proj 0) = ‖x‖
  rw [proj_zero, EuclideanSpace.norm_eq]
  unfold torusDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
  refine congrArg (· ^ 2) ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr ?_)
  rw [abs_one, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.mp hx)

theorem eq_zero_centered {x : E} (hx : x ∈ centered) (hz : proj x = 0) : x = 0 := by
  apply norm_eq_zero.mp
  rw [← show td x 0 = ‖x‖ from hx]
  simp [td, torusDist, hz]

variable {K : Field}

theorem residual_smooth_zero
    (ho : ∀ z, K (-z) = -K z)
    (hs : ∃ R : Field, ContDiffAt ℝ ∞ R 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : E), K z = K₀ z + R z) :
    ContDiffAt ℝ ∞ (K - K₀) 0 := by
  obtain ⟨R,hR,h⟩ := hs
  have he : ∀ᶠ z in 𝓝 (0 : E), z ≠ 0 → (K - K₀) z = R z := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz hne
    exact (show K z - K₀ z = R z by rw [hz hne, add_sub_cancel_left])
  have hneg : Tendsto (fun z : E => -z) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun z : E => -z) (𝓝 0) (𝓝 (-(0 : E))) := continuousAt_id.neg
    rwa [neg_zero] at ht
  have hodd (x : E) : (K - K₀) (-x) = -(K - K₀) x := by
    have h0 : K₀ (-x) = -K₀ x := by simp only [K₀, norm_neg, smul_neg]
    rw [Pi.sub_apply, Pi.sub_apply, ho, h0]
    abel
  have hc : ContDiffAt ℝ ∞ (fun z => (2 : ℝ)⁻¹ • (R z - R (-z))) 0 := by
    have hr : ContDiffAt ℝ ∞ (fun z => R (-z)) 0 :=
      ContDiffAt.comp (f := fun z : E => -z) 0 (show ContDiffAt ℝ ∞ R (-(0 : E)) by rwa [neg_zero])
        contDiffAt_id.neg
    exact (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul (hR.sub hr)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [he, hneg.eventually he] with z hz hn
  by_cases h0 : z = 0
  · subst z
    have hu : (K - K₀) 0 = 0 := self_neg (by simpa only [neg_zero] using hodd 0)
    rw [hu, neg_zero, sub_self, smul_zero]
  rw [← hz h0, ← hn (neg_ne_zero.mpr h0), hodd, sub_neg_eq_add, ← two_smul ℝ,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem smooth_residual
    (hs : ContDiffAt ℝ ∞ (K - K₀) 0)
    (hK : ∀ z, proj z ≠ 0 → ContDiffAt ℝ ∞ K z)
    {x : E} (hx : x ∈ centered) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (K - K₀) z := by
  have h (z : E) (hz : proj z ≠ 0) : ContDiffAt ℝ ∞ (K - K₀) z := by
    have hn : z ≠ 0 := fun he => hz (he ▸ proj_zero)
    exact (hK _ hz).sub (smooth_K₀ hn)
  by_cases h0 : proj x = 0
  · obtain rfl := eq_zero_centered hx h0
    filter_upwards [centered_nhds] with z hz
    by_cases ha : proj z = 0
    · rwa [eq_zero_centered hz ha]
    exact h z ha
  exact (continuous_proj.continuousAt.eventually_ne h0).mono h

theorem local_of_periodic (hp : Periodic3 K)
    (hl : ∀ x ∈ centered, IntegrableAtFilter K (𝓝 x)) : LocallyIntegrable K := by
  intro x
  obtain ⟨y,hy,hey⟩ := centered_rep x
  let e := Homeomorph.addRight (x-y)
  have he : K ∘ e = K := by
    funext z
    exact hp (z + (x-y)) z (by rw [proj_add, proj_sub, hey, sub_self, add_zero])
  have hm : (volume : Measure E).map e = volume := map_add_right_eq_self volume _
  have hn : Filter.map e (𝓝 y) = 𝓝 x := by
    rw [e.map_nhds_eq, show e y = x from (show y + (x-y) = x by abel)]
  have hb := e.isClosedEmbedding.measurableEmbedding.integrableAtFilter_map_iff
    (μ := (volume : Measure E)) (l := 𝓝 y) (f := K)
  rw [hm, hn, he] at hb
  exact hb.mpr (hl y hy)

theorem local_kernel (hp : Periodic3 K)
    (hs : ContDiffAt ℝ ∞ (K - K₀) 0)
    (hK : ∀ z, proj z ≠ 0 → ContDiffAt ℝ ∞ K z) : LocallyIntegrable K := by
  apply local_of_periodic hp
  intro z hz
  obtain ⟨s,hsub,hop,hz'⟩ := _root_.mem_nhds_iff.mp (smooth_residual hs hK hz)
  have hc : ContinuousOn (K - K₀) s := fun y hy => (show ContDiffAt ℝ ∞ (K - K₀) y from hsub hy).continuousAt.continuousWithinAt
  have hi := hc.integrableAt_nhdsWithin (μ := (volume : Measure E)) hop.measurableSet hz'
  rw [nhdsWithin_eq_nhds.mpr (hop.mem_nhds hz')] at hi
  simpa only [sub_add_cancel] using hi.add (local_K₀ z)

end ColdSheet.Three.Kernel
