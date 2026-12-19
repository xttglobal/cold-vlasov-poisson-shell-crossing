/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Torus

/-! # Volume on the quotient, the fundamental cube and the Euclidean cover -/
noncomputable section
open MeasureTheory Set Filter
namespace ColdSheet.Three

private theorem circle_cube (a : ℝ) :
    MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Ico a (a + 1))) volume := by
  rw [restrict_Ico_eq_restrict_Ioc]
  exact AddCircle.measurePreserving_mk 1 a

private theorem circle_rep :
    MeasurePreserving (fun y : UnitAddCircle => (AddCircle.equivIco 1 0 y).val)
      volume (volume.restrict (Ico 0 1)) := by
  let f : UnitAddCircle → ℝ := fun y => (AddCircle.equivIco 1 0 y).val
  have hf : Measurable f :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  refine ⟨hf, ?_⟩
  have hπ := circle_cube 0
  rw [zero_add] at hπ
  change (volume : Measure UnitAddCircle).map f = _
  rw [← hπ.map_eq, Measure.map_map hf hπ.measurable]
  refine Eq.trans ?_ (Measure.map_id (μ := volume.restrict (Ico (0:ℝ) 1)))
  exact Measure.map_congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    change (AddCircle.equivIco 1 0 (x : UnitAddCircle)).val = x
    have hx' : x ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hx
    rw [AddCircle.equivIco_coe_eq hx'])

theorem dq_pi : dq =
    (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ico 0 1)).map (WithLp.toLp 2) := by
  have h := measurePreserving_pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle))
    (fun _ => (volume : Measure ℝ).restrict (Ico 0 1)) (fun _ => circle_rep)
  rw [← h.map_eq, Measure.map_map (WithLp.measurable_toLp 2 _) h.measurable]
  rfl

theorem dq_le : dq ≤ (volume : Measure E) := by
  rw [dq_pi, ← Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (fun _ => Ico 0 1), ← (PiLp.volume_preserving_toLp (Fin 3)).map_eq]
  exact Measure.map_mono Measure.restrict_le_self (WithLp.measurable_toLp 2 _)

theorem dq_ac : dq ≪ (volume : Measure E) := dq_le.absolutelyContinuous

/-- A null set on the torus has a null total inverse image, including all translates. -/
theorem proj_null {s : Set Torus} (hs : MeasurableSet s) (h : torusVolume s = 0) :
    volume (proj ⁻¹' s) = 0 := by
  let π : (Fin 3 → ℝ) → Torus := fun x i => (x i : UnitAddCircle)
  let B : (Fin 3 → ℤ) → Set (Fin 3 → ℝ) :=
    fun k => univ.pi fun i => Ico (k i : ℝ) ((k i : ℝ) + 1)
  have hπ (k : Fin 3 → ℤ) :
      MeasurePreserving π (volume.restrict (B k)) torusVolume := by
    change MeasurePreserving π
      ((Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict (B k)) _
    unfold B
    rw [Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ (fun i => circle_cube (k i))
  have hbox (k : Fin 3 → ℤ) : volume ((π ⁻¹' s) ∩ B k) = 0 := by
    rw [← Measure.restrict_apply ((hπ k).measurable hs), (hπ k).measure_preimage hs.nullMeasurableSet]
    exact h
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).map_eq,
    Measure.map_apply (WithLp.measurable_toLp 2 _) (continuous_proj.measurable hs)]
  refine measure_mono_null ?_ (measure_iUnion_null hbox)
  intro x hx
  exact mem_iUnion.mpr ⟨fun i => ⌊x i⌋, hx, fun i _ => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩

end ColdSheet.Three
