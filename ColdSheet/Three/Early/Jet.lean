/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Time
import ColdSheet.Three.Geometry.Velocity
import ColdSheet.Three.Sheet.Classical

/-! # Position and first derivative as a compact family of trajectories -/
noncomputable section
open Set Function Metric
open scoped ContDiff
namespace ColdSheet.Three.Early

def indices := cube ×ˢ sphere (0 : E) 1
def jet (f : Field) (i : E × E) : E × E := (f i.1, fderiv ℝ f i.1 i.2)

lemma compact_indices : IsCompact indices := isCompact_cube.prod (isCompact_sphere _ _)

variable {f : ℝ → Field} {S T t : ℝ}

lemma jet_continuous (hf : ContDiffOn ℝ ∞ (uncurry f) (Ico 0 T ×ˢ univ))
    (hs : S < T) : ContinuousOn (uncurry (fun t => jet (f t))) (Icc 0 S ×ˢ indices) := by
  let P : ℝ × E × E → ℝ × E := fun z => (z.1,z.2.1)
  have hP : Continuous P := continuous_fst.prodMk continuous_snd.fst
  have hm : MapsTo P (Icc 0 S ×ˢ indices) (Ico 0 T ×ˢ univ) :=
    fun _ h => ⟨Icc_subset_Ico_right hs h.1,mem_univ _⟩
  have hd := (continuousOn_label_derivative hf).comp hP.continuousOn hm
  exact (hf.continuousOn.comp hP.continuousOn hm).prodMk
    (hd.clm_apply continuous_snd.snd.continuousOn)

lemma jet_deriv (hf : ContDiffOn ℝ ∞ (uncurry f) (Ico 0 T ×ˢ univ)) (ht : t ∈ Ioo 0 T)
    {u : Field} (hd : ∀ q, HasDerivAt (fun s => f s q) (u q) t) (i : E × E) :
    HasDerivAt (fun s => jet (f s) i) (jet u i) t :=
  (hd _).prodMk (label_time_derivative hf ht hd i.1 i.2)

lemma jet_le {X Y : Field} {B : ℝ}
    (h : ∀ q, ‖Y q-X q‖ ≤ B ∧ ‖fderiv ℝ Y q-fderiv ℝ X q‖ ≤ B) {i} (hi : i ∈ indices) :
    ‖jet Y i-jet X i‖ ≤ B := by
  have hm : ‖i.2‖ = 1 := mem_sphere_zero_iff_norm.mp hi.2
  have h' := (fderiv ℝ Y i.1-fderiv ℝ X i.1).le_opNorm i.2
  rw [hm,mul_one] at h'
  rw [Prod.norm_def]
  exact max_le (h i.1).1 (h'.trans (h i.1).2)

lemma of_jet_le {X Y : Field} {B : ℝ} (hB : 0 ≤ B)
    (hp : Periodic3 (Y-X)) (hA : Periodic3 (fderiv ℝ Y - fderiv ℝ X))
    (h : ∀ i ∈ indices, ‖jet Y i-jet X i‖ ≤ B) (q : E) :
    ‖Y q-X q‖ ≤ B ∧ ‖fderiv ℝ Y q-fderiv ℝ X q‖ ≤ B := by
  let p := rep (proj q)
  have he : proj q = proj p := (proj_rep _).symm
  have hu (v : E) (hv : ‖v‖ = 1) := h (p,v) ⟨rep_mem _,mem_sphere_zero_iff_norm.mpr hv⟩
  change ‖(Y-X) q‖ ≤ B ∧ ‖(fderiv ℝ Y - fderiv ℝ X) q‖ ≤ B
  rw [hp q p he,hA q p he]
  constructor
  · let v : E := EuclideanSpace.single 0 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hm := hu v hv
    rw [Prod.norm_def] at hm
    exact (max_le_iff.mp hm).1
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
    intro v hv
    have hm := hu v hv
    rw [Prod.norm_def] at hm
    exact (max_le_iff.mp hm).2

lemma of_pos_jet {X Y : Field} {B : ℝ} (hB : 0 ≤ B) (hX : Lift X) (hY : Lift Y)
    (h : ∀ i ∈ indices, ‖jet Y i-jet X i‖ ≤ B) (q : E) :
    ‖Y q-X q‖ ≤ B ∧ ‖fderiv ℝ Y q-fderiv ℝ X q‖ ≤ B := by
  refine of_jet_le hB ?_ ?_ h q
  · intro p r he
    simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using congrArg₂ (· - ·)
      (hY p r he) (hX p r he)
  · exact fun p r he => congrArg₂ (· - ·) (Geometry.lift_deriv hY p r he)
      (Geometry.lift_deriv hX p r he)

lemma of_vel_jet {X Y : Field} {B : ℝ} (hB : 0 ≤ B) (hX : Periodic3 X) (hY : Periodic3 Y)
    (h : ∀ i ∈ indices, ‖jet Y i-jet X i‖ ≤ B) (q : E) :
    ‖Y q-X q‖ ≤ B ∧ ‖fderiv ℝ Y q-fderiv ℝ X q‖ ≤ B :=
  of_jet_le hB (fun p r he => congrArg₂ (· - ·) (hY p r he) (hX p r he))
    (fun p r he => congrArg₂ (· - ·) (Geometry.periodic_deriv hY p r he)
      (Geometry.periodic_deriv hX p r he)) h q

end ColdSheet.Three.Early
