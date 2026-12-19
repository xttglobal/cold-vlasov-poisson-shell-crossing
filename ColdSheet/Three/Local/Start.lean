/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Identities
import ColdSheet.Three.Local.Near

/-! The div–curl equation is invertible at the identity and on an open
neighborhood. This supplies a smooth acceleration and an unconditional
local classical sheet. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ColdSheet.Three

namespace Local

variable {α : ℝ} {Γ K} {R : Inverse α}

def systemOp (R : Inverse α) (ha : 0 < α) (x : Jet α) : Jet α →L[ℝ] Jet α :=
  ContinuousLinearMap.id ℝ _ - errorOp R ha x

def acceleration (R : Inverse α) (ha : 0 < α) (x : Jet α) : Jet α :=
  (systemOp R ha x).inverse (source R ha x)

lemma system_smooth (R : Inverse α) (ha : 0 < α) :
    ContDiff ℝ ∞ (systemOp R ha) := contDiff_const.sub (error_smooth R ha)

lemma system_radius (R : Inverse α) (ha : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0:Jet α) r, x ∈ good α ∧ (systemOp R ha x).IsInvertible := by
  have h0 : (0:Jet α) ∈ good α := by
    refine ⟨1,zero_lt_one,fun p => ?_⟩
    rw [jacAt,show grad (0:Jet α) p = 0 from rfl,add_zero]
    exact LinearMap.det_id.ge
  have h1 : (systemOp R ha 0).IsInvertible := by
    rw [systemOp,error_zero,sub_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hU : IsOpen {x : Jet α | (systemOp R ha x).IsInvertible} :=
    ContinuousLinearEquiv.isOpen.preimage (system_smooth R ha).continuous
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp ((good_open α).inter hU) _ ⟨h0,h1⟩
  exact ⟨r,hr,fun x hx => h hx⟩

lemma fixed_iff (R : Inverse α) (ha : 0 < α) (x g : Jet α)
    (hi : (systemOp R ha x).IsInvertible) :
    acceleration R ha x = g ↔ source R ha x + errorOp R ha x g = g := by
  rw [acceleration,hi.inverse_apply_eq]
  change source R ha x = g - errorOp R ha x g ↔ _
  exact eq_sub_iff_add_eq

lemma start {R : Inverse α} (hg : IsGreen Γ K) (hR : Realizes K R)
    (ha : α ∈ Ioo (0:ℝ) 1) (φ : Potential) (hφ : Datum φ) :
    (times K φ).Nonempty := by
  obtain ⟨r,hr,h⟩ := system_radius R ha.1
  refine start_sheet (L := acceleration R ha.1) ha hr ?_ ?_ ?_ φ hφ
  · intro x hx
    have hi : ContDiffAt ℝ ∞ (fun y => (systemOp R ha.1 y).inverse) x :=
      (h x hx).2.contDiffAt_map_inverse.comp x (system_smooth R ha.1).contDiffAt
    exact (hi.clm_apply (source_smooth R ha.1).contDiffAt).contDiffWithinAt
  · intro x hx a
    have hy : translate a x ∈ ball 0 r := by
      rw [mem_ball_zero_iff,translate_norm]
      exact mem_ball_zero_iff.mp hx
    apply Eq.symm
    rw [fixed_iff R ha.1 _ _ (h _ hy).2,← translate_sum hR]
    exact congrArg (translate a) ((fixed_iff _ _ _ _ (h x hx).2).mp rfl)
  · intro x hx hs p
    obtain ⟨habs,g,he,hg'⟩ := physical_fixed hg hR ha x (h x hx).1 hs
    obtain ⟨j,hj,hJ⟩ := (h x hx).1
    exact ⟨hj.trans_le (hJ p),habs p,by rw [(fixed_iff _ _ _ _ (h x hx).2).mpr hg',he]⟩

end Local

theorem classicalStart {Γ K} (hg : IsGreen Γ K) : ∀ φ, Datum φ → (times K φ).Nonempty := by
  have ha : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨R,hR⟩ := Local.inverse_exists hg ha
  exact Local.start hg hR ha

end ColdSheet.Three
