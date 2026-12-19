/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.System
import ColdSheet.Three.Before.FixedForce

/-! Push the label amplitude through the background flow. The derivative of the
moving normal cancels the extra term from differentiating the velocity gradient. -/
noncomputable section
open Set Filter ColdSheet.Three.BeforeTime ColdSheet.Three.Density ColdSheet.Three.Geometry
open scoped Topology ContDiff RealInnerProductSpace
namespace ColdSheet.Three.Approx
variable {Γ φ : Potential} {K : Field} {X : Sheet} {t T : ℝ}

def labelWave (X : Sheet) (i : Fin 3) (a t : ℝ) (q : E) := a • amplitude X i t q
def displacement (X : Sheet) (i : Fin 3) (a t : ℝ) (q : E) :=
  A X t q (labelWave X i a t q)
def waveVelocity (X : Sheet) (i : Fin 3) (a t : ℝ) (q : E) :=
  DV X t q (labelWave X i a t q) + (a * gain X i t q) • waveNormal X i t q
def waveAccel (K : Field) (X : Sheet) (i : Fin 3) (a t : ℝ) (q : E) :=
  accelDeriv K X t q (labelWave X i a t q) +
    (a * contrast X i q t * normalRate X i t q) • waveNormal X i t q

private lemma operator_time {L : ℝ → Mat} {M : Mat} (hd : DifferentiableAt ℝ L t)
    (hv : ∀ v, HasDerivAt (fun s => L s v) (M v) t) : HasDerivAt L M t := by
  refine hd.hasDerivAt.congr_deriv ?_
  apply ContinuousLinearMap.ext
  intro v
  have h := hd.hasDerivAt.clm_apply (hasDerivAt_const t v)
  rw [map_zero,add_zero] at h
  exact h.unique (hv v)

lemma physical_deriv (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 T))
    (i : Fin 3) (a : ℝ) (ht : t ∈ Ioo 0 T) (q : E) :
    HasDerivAt (fun s => displacement X i a s q) (waveVelocity X i a t q) t ∧
    HasDerivAt (fun s => waveVelocity X i a s q) (waveAccel K X i a t q) t := by
  have hA := operator_time (M := DV X t q) (smooth_time (Sheet.smooth_A hx.1) ht q)
    (hx.1.deriv_A ht q)
  have hv : ContDiffOn ℝ ∞ (Function.uncurry (DV X)) (Ico 0 T ×ˢ univ) :=
    smooth_label_derivative hx.1.2.2.2.1
  have hV := operator_time (M := accelDeriv K X t q) (smooth_time hv ht q) (hx.1.deriv_DV ht q)
  have hW : HasDerivAt (fun s => labelWave X i a s q)
      ((a * gain X i t q) • normalLabel X i t q) t := by
    rw [← smul_smul]
    exact (state_deriv hx ht i q).1.const_smul a
  constructor
  · refine (hA.clm_apply hW).congr_deriv ?_
    rw [map_smul,normal_push hx (Ioo_subset_Ico_self ht)]
    rfl
  · have hG : HasDerivAt (fun s => a * gain X i s q)
        (a * contrast X i q t * normalRate X i t q) t := by
      rw [mul_assoc]
      exact (state_deriv hx ht i q).2.const_mul a
    refine ((hV.clm_apply hW).add (hG.smul (normal_deriv hg hφ hx ht i q))).congr_deriv ?_
    unfold waveAccel
    rw [map_smul,smul_neg]
    abel

lemma labelWave_smooth (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) (a : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (labelWave X i a)) (Ico 0 T ×ˢ univ) :=
  (contDiffOn_const (c := a)).smul (state_smooth hx i).fst

lemma waveAccel_smooth (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) (a : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (waveAccel K X i a)) (Ico 0 T ×ˢ univ) := by
  have hf : ContDiffOn ℝ ∞ (Function.uncurry (accelDeriv K X)) (Ico 0 T ×ˢ univ) :=
    smooth_label_derivative (u := fun t => F K (X.x t)) hx.1.smooth_force
  have hc := (coord i).contDiff.comp_contDiffOn (state_smooth hx i).fst
  exact (hf.clm_apply (labelWave_smooth hx i a)).add
    ((((contDiffOn_const (c := a)).mul hc).mul (rate_smooth hx i)).smul (normal_smooth hx i))

lemma waveVelocity_continuous (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) (a : ℝ) :
    ContinuousOn (Function.uncurry (waveVelocity X i a)) (Ico 0 T ×ˢ univ) :=
  (hx.1.continuous_DV.clm_apply (labelWave_smooth hx i a).continuousOn).add
    (((continuousOn_const (c := a)).mul (state_smooth hx i).continuousOn.snd).smul
      (normal_smooth hx i).continuousOn)

lemma physical_periodic (hg : IsGreen Γ K) (hx : Classical K φ X (Ico 0 T))
    (i : Fin 3) (a : ℝ) (ht : t ∈ Ico 0 T) :
    Periodic3 (labelWave X i a t) ∧ Periodic3 (waveVelocity X i a t) ∧
      Periodic3 (waveAccel K X i a t) := by
  have hy := (hx.1.2.1 t ht).1
  have hF := force_periodic hg hy (slice_smooth hx.1.2.2.1 ht) (hx.2 t ht)
  have hW : Periodic3 (labelWave X i a t) := fun p q h =>
    congrArg (fun z : State => a • z.1) (state_periodic hx ht i p q h)
  refine ⟨hW,?_,?_⟩
  · intro p q h
    have hv : DV X t p = DV X t q := (hx.1.2.1 t ht).2.1.derivative p q h
    unfold waveVelocity gain
    rw [hv,hW p q h,state_periodic hx ht i p q h,normal_periodic hx ht i p q h]
  · intro p q h
    have hf : accelDeriv K X t p = accelDeriv K X t q := hF.derivative p q h
    have ha : A X t p = A X t q := lift_deriv hy p q h
    unfold waveAccel contrast amplitude normalRate J
    rw [hf,ha,hW p q h,state_periodic hx ht i p q h,normal_periodic hx ht i p q h]

lemma physical_zero (hx : Classical K φ X (Ico 0 T)) (hT : 0 < T) (i : Fin 3) (a : ℝ) (q : E) :
    displacement X i a 0 q = 0 ∧ waveVelocity X i a 0 q = a • axes i := by
  obtain ⟨hw,hg⟩ := state_initial hx hT i q
  simp only [displacement,waveVelocity,labelWave,hw,hg,waveNormal_zero hx.1.1,
    smul_zero,map_zero,zero_add,mul_one,and_self]

lemma physical_formula (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) (a : ℝ)
    (ht : t ∈ Ico 0 T) (q : E) :
    ∃ m : E, (∀ v : E, ⟪m, A X t q v⟫ = v i) ∧
      waveAccel K X i a t q = fderiv ℝ (F K (X.x t)) q (labelWave X i a t q) +
        (labelWave X i a t q i / (J X t q * ‖m‖^2)) • m := by
  refine ⟨waveNormal X i t q,normal_pair hx ht i q,?_⟩
  rw [div_eq_mul_inv]
  rfl

end ColdSheet.Three.Approx
