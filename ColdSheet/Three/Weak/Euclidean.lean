/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Circles
import ColdSheet.Three.Force

/-! # The Euclidean superposition principle used in §10

Ambrosio and Trevisan, *Lecture notes on the DiPerna–Lions theory in
abstract measure spaces*, arXiv:1505.05292v2, Theorem 7.4, page 18.
Here n = 9, in three pairs of real coordinates and one triple. The ODE
on absolutely continuous curves is written in integral form. Functions
defined on the time interval are extended by clamping for evaluation.
-/
noncomputable section
open MeasureTheory Set Function Filter
namespace ColdSheet.Three.Weak

abbrev ATPath (T : ℝ) := C(Icc (0:ℝ) T, Ambient)
abbrev Drift := ℝ → Ambient → Ambient
abbrev ATTest := ℝ × Ambient → ℝ

scoped instance pathMeasurableSpace (T : ℝ) : MeasurableSpace (ATPath T) := borel _
scoped instance pathBorelSpace (T : ℝ) : BorelSpace (ATPath T) := ⟨rfl⟩

variable {T : ℝ}

def read (hT : 0 < T) (η : ATPath T) (t : ℝ) : Ambient :=
  η ⟨clampTime T t, clamp_mem hT.le t⟩

theorem continuous_read (hT : 0 < T) (η : ATPath T) : Continuous (read hT η) :=
  η.continuous.comp ((continuous_clampTime T).subtype_mk (clamp_mem hT.le))

theorem measurable_read (hT : 0 < T) (t : ℝ) : Measurable (fun η => read hT η t) :=
  (show Continuous (fun η : ATPath T => η ⟨clampTime T t, clamp_mem hT.le t⟩) from
    continuous_eval_const _).measurable

open scoped ContDiff in
def ATTestOn (ψ : ATTest) (T : ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ ∃ a b R : ℝ, 0 < a ∧ b < T ∧ 0 < R ∧
    ∀ t x, ψ (t,x) ≠ 0 → t ∈ Icc a b ∧ ‖x‖ ≤ R

def Solves (hT : 0 < T) (b : Drift) (η : ATPath T) : Prop :=
  IntegrableOn (fun s => b s (read hT η s)) (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T, read hT η t =
    read hT η 0 + ∫ s in Icc 0 t, b s (read hT η s)

open scoped ENNReal in
/-- The external theorem, restricted to the Euclidean dimension used here. -/
def EuclideanSuperposition : Prop :=
  ∀ (T : ℝ) (hT : 0 < T) (b : Drift) (ν : ℝ → Measure Ambient),
    Measurable (uncurry b) →
    (∀ t ∈ Icc 0 T, IsProbabilityMeasure (ν t)) →
    (∀ f : Ambient → ℝ, Continuous f → HasCompactSupport f →
      ContinuousOn (fun t => ∫ z, f z ∂ν t) (Icc 0 T)) →
    (∀ ψ : ATTest, ATTestOn ψ T →
      (∫ t in Icc 0 T, ∫ z, fderiv ℝ ψ (t,z) (1,b t z) ∂ν t) = 0) →
    (∫⁻ t in Icc 0 T, ∫⁻ z, ‖b t z‖ₑ ∂ν t) < ∞ →
    ∃ πp : Measure (ATPath T), IsProbabilityMeasure πp ∧
      (∀ t ∈ Icc 0 T, πp.map (fun η => read hT η t) = ν t) ∧
      ∀ᵐ η ∂πp, Solves hT b η

def ambientLaw (g : Curve) (t : ℝ) : Measure Ambient := (g t).map encode

def drift (K : Field) (g : Curve) (T : ℝ) (t : ℝ) (z : Ambient) : Ambient :=
  (spin z.1 z.2, fieldAt K (g (clampTime T t)) (decode z.1))

theorem drift_encode {t : ℝ} (ht : t ∈ Icc 0 T) (K : Field) (g : Curve) (z : Phase) :
    drift K g T t (encode z) =
      (spin (embed z.1) z.2, fieldAt K (g t) z.1) := by
  simp only [drift, encode, clamp_eq ht, decode_embed]

end ColdSheet.Three.Weak
