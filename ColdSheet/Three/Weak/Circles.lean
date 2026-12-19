/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Paths
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Embedding the phase space in nine real coordinates

The angular vector field is linear in the circle coordinates even off their
unit spheres. Its flow preserves each circle by an integrating factor. -/
noncomputable section
open MeasureTheory Set Function
open scoped ContDiff
namespace ColdSheet.Three.Weak

abbrev Angles := Fin 3 → ℂ
abbrev Ambient := Angles × E

def embed (x : Torus) : Angles := fun i => (AddCircle.toCircle (x i) : ℂ)
def encode (z : Phase) : Ambient := (embed z.1, z.2)

theorem continuous_embed : Continuous embed :=
  continuous_pi fun i => continuous_subtype_val.comp
    (AddCircle.continuous_toCircle.comp (continuous_apply i))

theorem continuous_encode : Continuous encode :=
  (continuous_embed.comp continuous_fst).prodMk continuous_snd

theorem embedding : MeasurableEmbedding embed := by
  refine (continuous_embed.isClosedEmbedding ?_).measurableEmbedding
  intro x y h
  funext i
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (congrFun h i))

def decode : Angles → Torus := embedding.invFun
def recover (u : Ambient) : Phase := (decode u.1, u.2)

theorem measurable_decode : Measurable decode := embedding.measurable_invFun

theorem measurable_recover : Measurable recover :=
  (measurable_decode.comp measurable_fst).prodMk measurable_snd

@[simp] theorem decode_embed (x : Torus) : decode (embed x) = x :=
  embedding.leftInverse_invFun x

@[simp] theorem recover_encode (z : Phase) : recover (encode z) = z := by
  simp [recover, encode]

def omega (i : Fin 3) : E →L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).comp ((2 * Real.pi : ℝ) • (PiLp.proj 2 _ i : E →L[ℝ] ℝ))

theorem embed_proj (q : E) (i : Fin 3) : embed (proj q) i = Complex.exp (omega i q) := by
  rw [embed, proj, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  congr 1
  change ((2 * Real.pi * q i : ℝ) : ℂ) * Complex.I =
    Complex.I * ((2 * Real.pi * q i : ℝ) : ℂ)
  exact mul_comm _ _

theorem smooth_angles : ContDiff ℝ ∞ (fun q => embed (proj q)) := by
  apply contDiff_pi.mpr
  intro i
  simp only [embed_proj]
  exact (omega i).contDiff.cexp

def spin (z : Angles) (v : E) : Angles := fun i => z i * omega i v

theorem continuous_spin : Continuous (uncurry spin) :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).mul
    ((omega i).continuous.comp continuous_snd)

theorem hasDerivAt_embed {u : ℝ → E} {v : E} {t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => embed (proj (u s))) (spin (embed (proj (u t))) v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [spin, embed_proj]
  exact ((omega i).hasFDerivAt.comp_hasDerivAt t hu).cexp

theorem spin_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, ‖spin (embed x) v‖ ≤ C * ‖v‖ := by
  refine ⟨∑ i, ‖omega i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro x v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg v))).mpr
  intro i
  rw [spin, embed, norm_mul, Circle.norm_coe, one_mul]
  exact ((omega i).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => norm_nonneg (omega j)) (Finset.mem_univ i)) (norm_nonneg v))

end ColdSheet.Three.Weak
