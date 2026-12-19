/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Volume
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Local integrability of a periodic kernel on the Euclidean cover -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Density

/-- The covering projection preserves volume on a unit box with arbitrary origin. -/
theorem measurePreserving_box (a : Fin 3 → ℝ) :
    MeasurePreserving proj (volume.restrict
      (WithLp.ofLp ⁻¹' (univ.pi fun i => Ico (a i) (a i + 1)))) torusVolume := by
  let box := univ.pi fun i => Ico (a i) (a i + 1)
  have hm : MeasurableSet box := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hp := PiLp.volume_preserving_ofLp (Fin 3)
  have hp' : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ))
      (volume.restrict (WithLp.ofLp ⁻¹' box)) (volume.restrict box) := by
    exact ⟨hp.measurable, by rw [← Measure.restrict_map hp.measurable hm, hp.map_eq]⟩
  have hi (i : Fin 3) : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Ico (a i) (a i + 1))) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    exact AddCircle.measurePreserving_mk 1 _
  have hπ : MeasurePreserving (fun x : Fin 3 → ℝ => fun i => (x i : UnitAddCircle))
      ((volume : Measure (Fin 3 → ℝ)).restrict box) torusVolume := by
    change MeasurePreserving _ ((Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict box) _
    unfold box
    rw [Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ hi
  exact hπ.comp hp'

theorem periodic_locally_integrable {K : Field} (hp : Periodic3 K) (hi : Integrable K dq) :
    LocallyIntegrable K := by
  intro x
  let a : Fin 3 → ℝ := fun i => x i - 1/2
  have hb : univ.pi (fun i => Ico (a i) (a i + 1)) ∈ 𝓝 x.ofLp :=
    set_pi_mem_nhds finite_univ (fun i _ => Ico_mem_nhds (by dsimp [a]; linarith)
      (by dsimp [a]; linarith))
  have hn := (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.preimage_mem_nhds hb
  have hu : Integrable (K ∘ rep) torusVolume := hi.comp_measurable measurable_rep
  have hk := (measurePreserving_box a).integrable_comp_of_integrable hu
  have he : (K ∘ rep) ∘ proj = K := funext fun z => hp _ _ (proj_rep _)
  rw [he] at hk
  exact ⟨_,hn,hk⟩

theorem dq_le_cube : dq ≤ (volume : Measure E).restrict cube := by
  calc
    dq = dq.restrict cube := (Measure.restrict_eq_self_of_ae_mem ae_mem_cube).symm
    _ ≤ _ := Measure.restrict_mono le_rfl dq_le

end ColdSheet.Three.Density
