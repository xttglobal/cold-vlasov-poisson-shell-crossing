/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Defs
import ColdSheet.Three.Before.Periodic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The Banach space of periodic C¹ displacements with Hölder derivative.
Store the divided differences as a bounded array. Uniform limits preserve
all three compatibility relations. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace ColdSheet.Three.Local

structure Pair where
  x : E
  y : E

instance : TopologicalSpace Pair := ⊥
instance : DiscreteTopology Pair := ⟨rfl⟩

abbrev Tuple := (E →ᵇ E) × (E →ᵇ Mat) × (Pair →ᵇ Mat)
def Raw := Tuple
instance : NormedAddCommGroup Raw := inferInstanceAs (NormedAddCommGroup Tuple)
instance : NormedSpace ℝ Raw := inferInstanceAs (NormedSpace ℝ Tuple)
instance : CompleteSpace Raw := inferInstanceAs (CompleteSpace Tuple)

def quotient (α : ℝ) (g : E → Mat) (p : Pair) : Mat :=
  (‖p.x - p.y‖ ^ α)⁻¹ • (g p.x - g p.y)

def compatible (α : ℝ) : Submodule ℝ Raw where
  carrier := {u | Periodic3 (u.1 : E → E) ∧
    (∀ x, HasFDerivAt (u.1 : E → E) (u.2.1 x) x) ∧
    ∀ p, u.2.2 p = quotient α u.2.1 p}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, fun x => hasFDerivAt_const (0 : E) x, fun p => ?_⟩
    change (0:Mat) = (‖p.x-p.y‖ ^ α)⁻¹ • ((0:Mat)-0)
    rw [sub_zero]
    ext x i
    simp
  add_mem' := by
    intro u v hu hv
    refine ⟨fun x y he => congrArg₂ (· + ·) (hu.1 x y he) (hv.1 x y he),
      fun x => (hu.2.1 x).add (hv.2.1 x), fun p => ?_⟩
    change u.2.2 p + v.2.2 p = _
    rw [hu.2.2,hv.2.2]
    change _ = (‖p.x-p.y‖ ^ α)⁻¹ • (u.2.1 p.x + v.2.1 p.x - (u.2.1 p.y + v.2.1 p.y))
    rw [add_sub_add_comm,smul_add]
    rfl
  smul_mem' := by
    intro c u hu
    refine ⟨fun x y he => congrArg (c • ·) (hu.1 x y he),
      fun x => (hu.2.1 x).const_smul c, fun p => ?_⟩
    change c • u.2.2 p = _
    rw [hu.2.2]
    change c • quotient α u.2.1 p = (‖p.x-p.y‖ ^ α)⁻¹ • (c • u.2.1 p.x - c • u.2.1 p.y)
    rw [quotient,smul_comm c,smul_sub c]

abbrev Jet (α : ℝ) : Type := compatible α
theorem compatible_closed (α : ℝ) : IsClosed (compatible α : Set Raw) := by
  apply isClosed_of_closure_subset
  intro z hz
  let l := 𝓝[(compatible α : Set Raw)] z
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  let L := comap (fun u : Jet α => u.val) l
  have ht : Tendsto (fun u : Jet α => u.val) L (𝓝 z) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  haveI : L.NeBot := by
    apply Filter.comap_neBot_iff.mpr
    intro t ht
    obtain ⟨a,ha,h'⟩ := Filter.nonempty_of_mem (inter_mem ht
      (show (compatible α : Set Raw) ∈ l from self_mem_nhdsWithin))
    exact ⟨⟨a,h'⟩,ha⟩
  have hproj : Tendsto (fun u : Jet α => (u.val : Tuple)) L (𝓝 (z : Tuple)) := ht
  have h1 (x : E) : Tendsto (fun u : Jet α => u.val.1 x) L (𝓝 (z.1 x)) :=
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto z.1).comp hproj.fst_nhds
  have h2 (x : E) : Tendsto (fun u : Jet α => u.val.2.1 x) L (𝓝 (z.2.1 x)) :=
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto z.2.1).comp hproj.snd_nhds.fst_nhds
  have h3 (p : Pair) : Tendsto (fun u : Jet α => u.val.2.2 p) L (𝓝 (z.2.2 p)) :=
    ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto z.2.2).comp hproj.snd_nhds.snd_nhds
  refine ⟨fun x y he => ?_, ?_, fun p => ?_⟩
  · exact tendsto_nhds_unique (h1 x) ((h1 y).congr'
      (Eventually.of_forall fun u => (u.property.1 x y he).symm))
  · exact hasFDerivAt_of_tendstoUniformly
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hproj.snd_nhds.fst_nhds)
      (fun u x => u.property.2.1 x) h1
  · have h := ((h2 p.x).sub (h2 p.y)).const_smul ((‖p.x-p.y‖ ^ α)⁻¹)
    exact tendsto_nhds_unique (h3 p) (h.congr'
      (Eventually.of_forall fun u => (u.property.2.2 p).symm))

instance (α : ℝ) : CompleteSpace (Jet α) := (compatible_closed α).completeSpace_coe

variable {α : ℝ}

def val (u : Jet α) : Field := u.val.1
def grad (u : Jet α) (x : E) : Mat := u.val.2.1 x

def eval (p : E) : Jet α →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u => val u p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by
      rw [one_mul]
      change ‖u.val.1 p‖ ≤ ‖(u.val : Tuple)‖
      exact (u.val.1.norm_coe_le_norm p).trans (le_max_left _ _))

theorem val_deriv (u : Jet α) (p : E) : HasFDerivAt (val u) (grad u p) p :=
  u.property.2.1 p

theorem val_periodic (u : Jet α) : Periodic3 (val u) := u.property.1

theorem ext_val {u v : Jet α} (h : ∀ x, val u x = val v x) : u = v := by
  have he : (u.val.1 : Field) = v.val.1 := funext h
  have hg : u.val.2.1 = v.val.2.1 := by
    ext1 x
    exact (u.property.2.1 x).unique (he.symm ▸ v.property.2.1 x)
  refine Subtype.ext (Prod.ext (BoundedContinuousFunction.ext h) (Prod.ext hg ?_))
  ext1 p
  rw [u.property.2.2 p, v.property.2.2 p, hg]

theorem norm_le {u : Jet α} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ p, ‖val u p‖ ≤ M)
    (hg : ∀ p, ‖grad u p‖ ≤ M) (hh : ∀ p, ‖quotient α (grad u) p‖ ≤ M) : ‖u‖ ≤ M := by
  change max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖) ≤ M
  exact max_le ((BoundedContinuousFunction.norm_le hM).mpr hv) (max_le
    ((BoundedContinuousFunction.norm_le hM).mpr hg)
    ((BoundedContinuousFunction.norm_le hM).mpr (fun p => by rw [u.property.2.2]; exact hh p)))

theorem norm_grad_le (u : Jet α) (p : E) : ‖grad u p‖ ≤ ‖u‖ :=
  (u.val.2.1.norm_coe_le_norm p).trans ((le_max_left _ _).trans (le_max_right _ _))

end ColdSheet.Three.Local
