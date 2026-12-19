/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Side
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import ColdSheet.Three.Volume
import ColdSheet.Three.Regular

/-! # Cubic cells, their exact distribution and the transport plan
Use the one-dimensional half-open cell count in each coordinate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ColdSheet.Three.Sheet

variable {n : ℕ} (hn : 0 < n)

def cell (q : E) : Index n := fun i => cellIdx hn (q i)

lemma measurable_cell : Measurable (cell hn) :=
  measurable_pi_lambda _ fun i => (measurable_cellIdx hn).comp
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable

def unitCell : Set E := {q | ∀ i, q i ∈ Ico (0:ℝ) 1}

lemma ae_unitCell : ∀ᵐ q ∂dq, q ∈ unitCell := by
  have hm : MeasurableSet unitCell := by
    rw [unitCell,Set.setOf_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable
  refine (ae_map_iff measurable_rep.aemeasurable hm).mpr (Eventually.of_forall ?_)
  intro q i
  have h := (AddCircle.equivIco (1 : ℝ) 0 (q i)).property
  exact ⟨h.1,h.2.trans_le (zero_add 1).le⟩

lemma unitCell_subset : unitCell ⊆ cube := fun _ h i => Ico_subset_Icc_self (h i)

lemma grid_close {q : E} (hq : q ∈ unitCell) : ‖grid (cell hn q) - q‖ ≤ 2/n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, le_trans
    (Finset.sum_le_sum (g := fun _ => ((1:ℝ)/n)^2) ?_) ?_⟩
  · intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖((cellIdx hn (q i) : ℕ) : ℝ) / n - q i‖ ≤ 1 / (n:ℝ)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨ha,hb⟩ := cellIdx_mem hn (hq i)
    constructor <;> field_simp <;> linarith
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    norm_num

lemma cell_mass (i : Index n) :
    dq.map (cell hn) {i} = ENNReal.ofReal (((n:ℝ)^3)⁻¹) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [dq_pi, Measure.map_map (measurable_cell hn) (WithLp.measurable_toLp 2 _),
    Measure.map_apply ((measurable_cell hn).comp (WithLp.measurable_toLp 2 _))
      (measurableSet_singleton i)]
  have hset : (cell hn ∘ WithLp.toLp 2) ⁻¹' {i} =
      univ.pi (fun j => cellIdx hn ⁻¹' {i j}) := by
    ext q
    simp [cell,funext_iff]
  rw [hset, Measure.pi_pi]
  simp only [cell_measure, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (n:ℝ)^3),
    ENNReal.ofReal_pow (by positivity : 0 ≤ (n:ℝ)),ENNReal.inv_pow]

lemma cell_law : dq.map (cell hn) =
    ENNReal.ofReal (((n:ℝ)^3)⁻¹) • ∑ i, Measure.dirac (i : Index n) := by
  apply Measure.ext_of_singleton
  intro i
  rw [cell_mass]
  simp [Measure.dirac_apply',Set.indicator_apply]

lemma cell_integral (f : Index n → E) :
    (∫ q, f (cell hn q) ∂dq) = (((n:ℝ)^3)⁻¹) • ∑ i, f i := by
  rw [← integral_map (measurable_cell hn).aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  letI : IsFiniteMeasure (dq.map (cell hn)) := inferInstance
  rw [integral_fintype Integrable.of_finite,Finset.smul_sum]
  simp only [measureReal_def,cell_mass,ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n:ℝ)^3)⁻¹)]

def particlePhase (P : Particles n) (t : ℝ) (i : Index n) : Phase :=
  (proj (P.x t i), P.v t i)

lemma push_particles (P : Particles n) (t : ℝ) :
    dq.map (particlePhase P t ∘ cell hn) = empirical P t := by
  have hm := measurable_of_finite (particlePhase P t)
  rw [← Measure.map_map hm (measurable_cell hn), cell_law, Measure.map_smul,
    Measure.map_finset_sum' hm.aemeasurable]
  simp_rw [Measure.map_dirac' hm]
  rfl

lemma continuous_cost : Continuous (fun z : Phase × Phase => cost z.1 z.2) := by
  unfold cost torusDist
  apply Continuous.add
  · refine Continuous.sqrt (continuous_finsetSum _ fun i _ => ?_)
    exact (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).dist
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).pow 2
  · exact ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).norm

theorem transport_bound {P : Particles n} {X : Sheet} {T t D : ℝ}
    (hX : Regularity X (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (h : ∀ q ∈ unitCell, td (P.x t (cell hn q)) (X.x t q) +
      ‖P.v t (cell hn q) - X.v t q‖ ≤ D) :
    W₁ (empirical P t) (law X t) ≤ ENNReal.ofReal D := by
  let f := fun q => (particlePhase P t (cell hn q), phaseMap X t q)
  have hm : Measurable f :=
    ((measurable_of_finite (particlePhase P t)).comp (measurable_cell hn)).prodMk
      (continuous_phaseMap hX ht).measurable
  have hc : Coupling (empirical P t) (law X t) (dq.map f) := by
    rw [Coupling,Measure.map_map measurable_fst hm,Measure.map_map measurable_snd hm]
    exact ⟨push_particles hn P t,rfl⟩
  apply iInf_le_of_le (dq.map f)
  apply iInf_le_of_le hc
  rw [lintegral_map continuous_cost.measurable.ennreal_ofReal hm]
  apply le_trans (b := ∫⁻ _q, ENNReal.ofReal D ∂dq)
  · exact lintegral_mono_ae (ae_unitCell.mono fun q hq => ENNReal.ofReal_le_ofReal (h q hq))
  · simp

end ColdSheet.Three.Sheet
