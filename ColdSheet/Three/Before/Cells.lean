/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Volume
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Integrals on a deformed fundamental cell -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ColdSheet.Three

def cell : Set E := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

lemma measurableSet_cell : MeasurableSet cell := by
  rw [show cell = ⋂ i : Fin 3, {x : E | x i ∈ Ico (0 : ℝ) 1} from by ext; simp [cell]]
  exact MeasurableSet.iInter fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ)
    i).measurable measurableSet_Ico

lemma dq_cell : dq = volume.restrict cell := by
  rw [dq_pi, ← Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (fun _ => Ico 0 1), ← (PiLp.volume_preserving_toLp (Fin 3)).map_eq,
    Measure.restrict_map (WithLp.measurable_toLp 2 _) measurableSet_cell]
  have he : WithLp.toLp 2 ⁻¹' cell = univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) 1) := by
    ext x
    simp [cell, Set.mem_pi]
  rw [he]
  rfl

def periods : AddSubgroup E where
  carrier := {q | proj q = 0}
  zero_mem' := proj_zero
  add_mem' := by
    intro x y hx hy
    change proj x = 0 at hx
    change proj y = 0 at hy
    change proj (x + y) = 0
    rw [proj_add,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change proj x = 0 at hx
    change proj (-x) = 0
    rw [← zero_sub,proj_sub,proj_zero,hx,sub_zero]

instance countable_periods : Countable periods := by
  let l : (Fin 3 → ℤ) → E := fun n => WithLp.toLp 2 fun i => (n i : ℝ)
  have hs : (periods : Set E) ⊆ range l := by
    intro q hq
    have h (i : Fin 3) : ∃ n : ℤ, n • (1 : ℝ) = q i := by
      rw [← AddCircle.coe_eq_zero_iff]
      exact congrFun (show proj q = 0 from hq) i
    choose n hn using h
    refine ⟨n,?_⟩
    ext i
    change (n i : ℝ) = q i
    simpa only [zsmul_eq_mul,mul_one] using hn i
  exact ((countable_range l).mono hs).to_subtype

lemma rep_cell (q : Torus) : rep q ∈ cell := by
  intro i
  have h := (AddCircle.equivIco 1 0 (q i)).property
  exact ⟨h.1, h.2.trans_eq (zero_add _)⟩

lemma rep_proj_cell {q : E} (hq : q ∈ cell) : rep (proj q) = q := by
  ext i
  have hi : q i ∈ Ico (0 : ℝ) (0+1) := by simpa only [zero_add] using hq i
  change (AddCircle.equivIco 1 0 (q i : UnitAddCircle)).val = q i
  rw [AddCircle.equivIco_coe_eq hi]

lemma translate_cell (q : E) : ∃! a : periods, a +ᵥ q ∈ cell := by
  let a : periods := ⟨rep (proj q) - q, show proj (rep (proj q) - q) = 0 by
    rw [proj_sub,proj_rep,sub_self]⟩
  have ha : a +ᵥ q = rep (proj q) := sub_add_cancel _ _
  refine ⟨a,?_,?_⟩
  · change a +ᵥ q ∈ cell
    rw [ha]
    exact rep_cell _
  intro b hb
  suffices he : (b : E) + q = (a : E) + q from Subtype.ext (add_right_cancel he)
  change b +ᵥ q = a +ᵥ q
  rw [ha, ← rep_proj_cell hb]
  have hb' : proj (b +ᵥ q) = proj q := by
    change proj ((b : E) + q) = _
    rw [proj_add, show proj b = 0 from b.property, zero_add]
  rw [hb']

lemma cell_fd : IsAddFundamentalDomain periods cell (volume : Measure E) :=
  IsAddFundamentalDomain.mk' measurableSet_cell.nullMeasurableSet translate_cell

lemma image_cell_fd {Y : Field} (hl : Lift Y) (hc : Continuous Y) (hb : Function.Bijective Y) :
    IsAddFundamentalDomain periods (Y '' cell) (volume : Measure E) := by
  have hm : MeasurableSet (Y '' cell) :=
    (hc.measurableEmbedding hb.1).measurableSet_image' measurableSet_cell
  refine IsAddFundamentalDomain.mk' hm.nullMeasurableSet ?_
  intro x
  obtain ⟨q,rfl⟩ := hb.2 x
  have he (a : periods) : Y (a +ᵥ q) = a +ᵥ Y q := by
    have h : Y ((a : E) + q) - ((a : E) + q) = Y q - q :=
      hl ((a : E) + q) q (by rw [proj_add,show proj a = 0 from a.property,zero_add])
    change Y ((a : E) + q) = (a : E) + Y q
    rw [sub_eq_iff_eq_add.mp h, add_comm (a : E) q, ← add_assoc, sub_add_cancel, add_comm]
  obtain ⟨a,ha,hunique⟩ := translate_cell q
  refine ⟨a,⟨a +ᵥ q,ha,he a⟩,?_⟩
  rintro b ⟨p,hp,hp'⟩
  apply hunique
  rw [← hb.1 (hp'.trans (he b).symm)]
  exact hp

/-- Change of variables on lifts, with the image cell replaced by the
original integration cell for an arbitrary periodic Bochner integrand. -/
theorem integral_lift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y : Field} (hl : Lift Y) (hc : Differentiable ℝ Y) (hb : Function.Bijective Y)
    {g : E → G} (hg : Periodic3 g) :
    (∫ x, g x ∂dq) = ∫ q, |(fderiv ℝ Y q).toLinearMap.det| • g (Y q) ∂dq := by
  haveI : VAddInvariantMeasure periods E volume := ⟨fun a s _ => measure_preimage_add _ _ _⟩
  have hper (a : periods) (x : E) : g (a +ᵥ x) = g x :=
    hg _ _ (show proj ((a : E) + x) = proj x by
      rw [proj_add, show proj a = 0 from a.property, zero_add])
  rw [dq_cell, cell_fd.setIntegral_eq (image_cell_fd hl hc.continuous hb) hper]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_cell
    (fun q _ => (hc q).hasFDerivAt.hasFDerivWithinAt) hb.1.injOn g

end ColdSheet.Three
