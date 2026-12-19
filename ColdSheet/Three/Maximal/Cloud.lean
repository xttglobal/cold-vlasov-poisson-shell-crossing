/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Bounds
import ColdSheet.Three.Geometry.ContactCount
import ColdSheet.Three.Weak.Signed

/-! # Measurable clouds of particles with independent radii -/
noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Geometry
variable {χ Γ : Potential} {K : Field} {κ : ℝ}
  {α : Type*} [MeasurableSpace α] {r : α → ℝ} {x v : α → E}

theorem measurable_bump (hχ : Mollifier χ) (hr : Measurable r) (hx : Measurable x) :
    Measurable (fun i => bump χ (r i) (x i)) := by
  have hm : Measurable Kernel.center := by
    apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    exact measurable_pi_lambda _ fun i => measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) Kernel.lo).measurable.comp (measurable_pi_apply i))
  exact (hr.pow_const (3:ℕ)).inv.mul (hχ.1.continuous.measurable.comp
    (hr.inv.smul (hm.comp (continuous_proj.measurable.comp hx))))

theorem measurable_soft_apply (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hr : Measurable r) (hx : Measurable x) (hv : Measurable v) (hκ : 0 < κ)
    (h : ∀ i, κ ≤ r i) :
    Measurable (fun i => fderiv ℝ (softened K χ (r i)) (x i) (v i)) := by
  have h₁ := Kernel.residual_smooth_zero (Kernel.odd_kernel hg) hg.2.2.2.2.2.2.2.2.2.1
  have h₂ := fun z hz => Kernel.smooth_off hg (x := z) hz
  let f := fun s => Kernel.avg K χ (max κ s)
  have hc : Continuous (uncurry f) := by
    rw [continuous_iff_continuousAt]
    intro p
    have h₃ := Kernel.avg_smooth_pos (Kernel.local_kernel hg.2.1 h₁ h₂) hχ
      (lt_of_lt_of_le hκ (le_max_left κ p.1)) p.2
    exact h₃.continuousAt.comp (f := fun q : ℝ × E => (max κ q.1,q.2)) (by fun_prop)
  have hm : Measurable (fun i => fderiv ℝ (f (r i)) (x i) (v i)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      (((measurable_fderiv_with_param ℝ hc).comp (hr.prodMk hx)).prodMk hv)
  have he (i) : softened K χ (r i) = f (r i) := by
    rw [Kernel.avg_pos (hκ.trans_le (h i))]
    simp only [f,max_eq_right (h i)]
  simp_rw [he]
  exact hm

lemma soft_cloud_bound (hg : IsGreen Γ K) (hχ : Mollifier χ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l ∈ Icc κ (1/8:ℝ), ∀ z w : E, ‖w‖ ≤ l →
      ‖fderiv ℝ (softened K χ l) z w‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := (softBounds hg hχ).2 1
  refine ⟨C/κ^3,by positivity,?_⟩
  intro l hl z w hw
  have hl' : l ≤ 1 := hl.2.trans (by norm_num)
  have h := hb l ⟨hκ.trans_le hl.1,hl'⟩ z
  rw [norm_iteratedFDeriv_one] at h
  refine ((fderiv ℝ (softened K χ l) z).le_opNorm w).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (hw.trans hl')).trans (h.trans ?_)
  exact div_le_div_of_nonneg_left hC.le (pow_pos hκ 3)
    (pow_le_pow_left₀ hκ.le (hl.1.trans (le_add_of_nonneg_right (td_nonneg _ _))) 3)

lemma bump_cloud_bound (hχ : Mollifier χ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, κ ≤ l → ∀ z : E, |bump χ l z| ≤ C := by
  obtain ⟨C,hC,hb⟩ := bump_bound hχ
  refine ⟨C/κ^3,by positivity,?_⟩
  intro l hl z
  have h := (hb l (hκ.trans_le hl) z 0).1
  rw [sub_zero] at h
  exact h.trans (div_le_div_of_nonneg_left hC.le (pow_pos hκ 3) (pow_le_pow_left₀ hκ.le hl 3))

lemma bump_nonnegative (hχ : Mollifier χ) {r : ℝ} (hr : 0 < r) (z : E) : 0 ≤ bump χ r z :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 3)) (hχ.2.1 _)

def cloud (χ : Potential) (X : Sheet) (T : ℝ) (r : Trajectory → ℝ)
    (γ : Trajectory) (p : ℝ × E) : ℝ≥0∞ :=
  ENNReal.ofReal (bump χ (r γ) (p.2 - refPos X T p.1 γ))

def cloudForce (K : Field) (χ : Potential) (X : Sheet) (T : ℝ) (r : Trajectory → ℝ)
    (u : ℝ → Trajectory → E) (γ : Trajectory) (p : ℝ × E) : E :=
  fderiv ℝ (softened K χ (r γ)) (p.2-refPos X T p.1 γ) (u p.1 γ)

variable {X : Sheet} {T : ℝ} {w : Trajectory → ℝ} {u : ℝ → Trajectory → E}

theorem measurable_cloud (hχ : Mollifier χ) (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hw : Measurable w) : Measurable (uncurry (cloud χ X T w)) :=
  (measurable_bump hχ (hw.comp measurable_fst) ((measurable_snd.comp measurable_snd).sub
    ((measurable_refPos hT hr).comp ((measurable_fst.comp measurable_snd).prodMk
      measurable_fst)))).ennreal_ofReal

theorem measurable_cloudForce (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hw : Measurable w) (hu : Measurable (uncurry u)) (hκ : 0 < κ)
    (h : ∀ γ, κ ≤ w γ) : Measurable (uncurry (cloudForce K χ X T w u)) :=
  measurable_soft_apply hg hχ (hw.comp measurable_fst) ((measurable_snd.comp measurable_snd).sub
    ((measurable_refPos hT hr).comp ((measurable_fst.comp measurable_snd).prodMk
      measurable_fst))) (hu.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
        hκ (fun p => h p.1)

end ColdSheet.Three.Weak
