/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Average
import ColdSheet.Three.Torus

/-! Oddness, periodicity and consistency of the mollified force. -/
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

variable {Γ : Potential} {K : Field} {χ : Potential}

theorem self_neg {x : E} (hx : x = -x) : x = 0 := by
  have h : (2 : ℝ) • x = 0 := (two_smul ℝ x).trans (by nth_rw 1 [hx]; exact neg_add_cancel _)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem odd_kernel (hg : IsGreen Γ K) (x : E) : K (-x) = -K x :=
  hg.2.2.2.2.2.2.2.1 x

theorem smooth_off (hg : IsGreen Γ K) {x : E} (hx : proj x ≠ 0) :
    ContDiffAt ℝ ∞ K x := by
  have h := hg.2.2.2.2.2.2.1
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ Γ) x := (h _ hx).1.fderiv_right (by simp)
  have hc : ContDiffAt ℝ ∞ (gradient Γ) x :=
    (toDual ℝ E).symm.contDiff.contDiffAt.comp x hd
  refine hc.neg.congr_of_eventuallyEq ?_
  filter_upwards [continuous_proj.continuousAt.eventually_ne hx] with y hy using (h y hy).2

theorem tendsto_softened (hg : IsGreen Γ K) (hχ : Mollifier χ) {z : E} (hz : proj z ≠ 0) :
    Tendsto (fun ε => softened K χ ε z) (𝓝[>] 0) (𝓝 (K z)) := by
  have h : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ K y :=
    (continuous_proj.continuousAt.eventually_ne hz).mono fun _ hy => smooth_off hg hy
  have hc : ContinuousAt (fun ε => avg K χ ε z) (0 : ℝ) :=
    (avg_smooth_zero h hχ).continuousAt.comp
      (f := fun ε : ℝ => (ε,z)) (continuousAt_id.prodMk continuousAt_const)
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [avg_zero hχ] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [avg_pos hε]

attribute [local instance] volume_neg

theorem softened_neg (hg : IsGreen Γ K) (hχ : Mollifier χ) (ε : ℝ) (x : E) :
    softened K χ ε (-x) = -softened K χ ε x := by
  by_cases he : ε = 0
  · simpa only [softened, if_pos he] using odd_kernel hg x
  simp only [softened, if_neg he]
  rw [← integral_neg_eq_self (fun z : E => χ z • K (-x - ε • z)) volume, ← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [hχ.2.2.1 _ _ (norm_neg z), smul_neg, show -x - -(ε • z) = -(x - ε • z) by abel, odd_kernel hg, smul_neg]

theorem softened_zero (hg : IsGreen Γ K) (hχ : Mollifier χ) (ε : ℝ) :
    softened K χ ε 0 = 0 :=
  self_neg (by simpa only [neg_zero] using softened_neg hg hχ ε 0)

theorem periodic_avg (h : Periodic3 K) (χ : Potential) (ε : ℝ) : Periodic3 (avg K χ ε) := by
  intro x y hxy
  unfold avg
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [h (x - ε • z) (y - ε • z) (by rw [proj_sub, proj_sub, hxy])]

theorem periodic_derivative (h : Periodic3 K) (j : ℕ) :
    Periodic3 (iteratedFDeriv ℝ j K) := by
  intro x y hxy
  have he : (fun z => K (z + (y-x))) = K := by
    funext z
    exact h _ _ (by rw [proj_add, proj_sub, hxy, sub_self, add_zero])
  have hd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := K) j (y-x) x
  rw [he, show x + (y-x) = y by abel] at hd
  exact hd

end ColdSheet.Three.Kernel
