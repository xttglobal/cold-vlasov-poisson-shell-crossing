/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.CellInverse
import ColdSheet.Three.Geometry.Strips

/-! # A uniform cubic count on one annulus of the labels -/
noncomputable section
open Set Metric MeasureTheory
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window}
  {τ t γ r ρ : ℝ} {p q : E}

def nearby (Y : Sheet) (I : Set ℝ) (q : E) (ρ : ℝ) :=
  {x : ℝ × E | x.1 ∈ I ∧ td (Y.x x.1 x.2) (Y.x x.1 q) ≤ ρ}

def shell (Y : Sheet) (I : Set ℝ) (q : E) (ρ r : ℝ) :=
  {x : ℝ × E | x ∈ nearby Y I q ρ ∧ td x.2 q ∈ Icc (r/2) r}

def nearLift (q p : E) := wrap (p-q) + q

lemma proj_nearLift (p q : E) : proj (nearLift q p) = proj p := by
  rw [nearLift,proj_add,proj_wrap,proj_sub,sub_add_cancel]

lemma norm_nearLift (p q : E) : ‖nearLift q p - q‖ = td p q := by
  rw [nearLift,add_sub_cancel_right,norm_wrap]

lemma shell_lift (hy : MapClass X Y w t) {z} (hz : z ∈ shell Y (w.interval t) q ρ r) :
    td (Y.x z.1 (nearLift q z.2)) (Y.x z.1 q) ≤ ρ ∧
    r/2 ≤ td (nearLift q z.2) q ∧ ‖nearLift q z.2 - q‖ ≤ r := by
  rw [norm_nearLift]
  unfold td
  rw [lift_td_eq (hy.2.1.1 z.1 hz.1.1).1 (proj_nearLift _ _),proj_nearLift]
  exact ⟨hz.1.2,hz.2⟩

lemma finite_directions (hγ : 0 < γ) : ∃ s : Finset E, ∀ r : ℝ, 0 < r →
    ∀ v : E, ‖v‖ ≤ r → ∃ a ∈ s, ‖v-r • a‖ ≤ γ*r/2 := by
  obtain ⟨s,_,hs,h⟩ := (isCompact_closedBall (0:E) 1).finite_cover_balls (half_pos hγ)
  refine ⟨hs.toFinset,fun r hr v hv => ?_⟩
  have hm : r⁻¹ • v ∈ closedBall (0:E) 1 := by
    rwa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
  obtain ⟨a,ha,hv'⟩ := mem_iUnion₂.mp (h hm)
  refine ⟨a,hs.mem_toFinset.mpr ha,?_⟩
  rw [mem_ball,dist_eq_norm] at hv'
  have hh : ‖r • (r⁻¹ • v - a)‖ ≤ r*(γ/2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hv'.le hr.le
  rw [smul_sub,smul_inv_smul₀ hr.ne'] at hh
  refine hh.trans_eq ?_
  ring

lemma axis_measure {ℓ : E →L[ℝ] ℝ} {B : ℝ} (hB : 0 < B) (hℓ : ‖ℓ‖ ≤ B) (hp : ‖p-q‖ ≤ r) :
    |ℓ (p-q)| ≤ B*r := by
  rw [← Real.norm_eq_abs]
  exact (ℓ.le_opNorm _).trans (mul_le_mul hℓ hp (norm_nonneg _) hB.le)

/-- The extra label coordinate varies over an interval of length O(r).
Each strip of width ρ confines time to O(ρ/r) and space to O(ρ). -/
theorem annulus_count (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      MapClass X Y w t → ∀ q ∈ cube, ∀ r ∈ Ioc (0:ℝ) 1, ∀ ρ ∈ Ioc 0 (δ*r),
        ((volume.restrict (w.interval t)).prod dq).real (shell Y (w.interval t) q ρ r) ≤
          C * ρ^3 := by
  obtain ⟨δ,γ,B,D,hδ,hδ1,hγ,hB,hD,hinv⟩ := cell_inverse hτ hc hi
  obtain ⟨C,hC,hcount⟩ := cell_count
  obtain ⟨s,hs⟩ := finite_directions hγ
  let K := C * (2*B+1) * D^4
  have hK : 0 < K := by unfold K; positivity
  refine ⟨δ,s.card*K+1,hδ,hδ1,by positivity,?_⟩
  intro w Y t hw hη hsm hy q hq r hr ρ hρ
  haveI : IsFiniteMeasure (volume.restrict (w.interval t)) := by unfold Window.interval; infer_instance
  let T (a : E) := {x : ℝ × E | x ∈ shell Y (w.interval t) q ρ r ∧
    ‖(nearLift q x.2 - q) - r • a‖ ≤ γ*r/2}
  have hsub (x) (hx : x ∈ shell Y (w.interval t) q ρ r) : ∃ a ∈ s, x ∈ T a := by
    obtain ⟨a,ha,h⟩ := hs r hr.1 _ (shell_lift hy hx).2.2
    exact ⟨a,ha,hx,h⟩
  have hρr := hρ.2.trans (mul_le_of_le_one_left hr.1.le hδ1)
  have ht (a) (_ : a ∈ s) :
      ((volume.restrict (w.interval t)).prod dq).real (T a) ≤ K * ρ^3 := by
    rcases (T a).eq_empty_or_nonempty with he|⟨z,hz⟩
    · rw [he,measureReal_empty]
      exact mul_nonneg hK.le (pow_nonneg hρ.1.le _)
    obtain ⟨hz₀,hz₁,hz₂⟩ := shell_lift hy hz.1
    obtain ⟨ℓ,hℓ,hi'⟩ := hinv w Y t hw hη hsm hy q hq r hr ρ hρ.2
      z.1 hz.1.1.1 _ hz₀ hz₁ hz₂
    have hnear (x) (hx : x ∈ T a) : ‖nearLift q x.2 - nearLift q z.2‖ ≤ γ*r := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (nearLift q x.2 - q)
        (r • a) (nearLift q z.2 - q)
      rw [sub_sub_sub_cancel_right,norm_sub_rev (r • a)] at hh
      exact hh.trans ((add_le_add hx.2 hz.2).trans_eq (add_halves _))
    refine hcount w t B D r ρ hB hD hρ.1 hρr (T a) (fun x => ℓ (nearLift q x.2 - q))
      (fun x hx => axis_measure hB hℓ (shell_lift hy hx.1).2.2) ?_
    intro x hx y hy' hxy
    rw [← map_sub,sub_sub_sub_cancel_right] at hxy
    have h₁ := shell_lift hy hx.1
    have h₂ := shell_lift hy hy'.1
    have h := hi' x.1 hx.1.1.1 y.1 hy'.1.1.1 _ _ (hnear x hx) (hnear y hy') h₁.2.2
      h₂.2.2 h₁.1 h₂.1 hxy
    have hd := td_le_norm_sub (nearLift q x.2) (nearLift q y.2)
    unfold td at hd
    rw [proj_nearLift,proj_nearLift] at hd
    exact (add_le_add_left hd _).trans h
  refine (finite_cover_count s T hsub ht).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hρ.1.le _)

end ColdSheet.Three.Geometry
