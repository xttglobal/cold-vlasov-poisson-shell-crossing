/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Data
import ColdSheet.Three.Local.Momentum
import ColdSheet.Three.Local.RelativeForce
import ColdSheet.Three.Before.Gluing

/-! A common lifespan after every change to Eulerian labels, followed by
agreement on the overlap with the original classical solution. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ColdSheet.Three
namespace Local

variable {Γ K} {α M : ℝ}

theorem restart_time (hg : IsGreen Γ K) (ha : α ∈ Ioo (0:ℝ) 1) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
      ∀ j : ℝ, 0 < j → (∀ p, j ≤ jac Y p) →
      ∀ v w : Jet α, ‖v‖ ≤ M → ‖w‖ ≤ M → ContDiff ℝ ∞ (val v) →
        ContDiff ℝ ∞ (val w) → val w ∘ Y = F K Y →
        ∃ Z, LocalMotion K Z δ ∧ Z.x 0 = Y ∧ Z.v 0 = val v ∘ Y := by
  obtain ⟨R,hR⟩ := inverse_exists hg ha
  obtain ⟨r,hr,h⟩ := system_radius R ha.1
  have hp : ContDiffOn ℝ ∞ (response R ha.1) (ball 0 r) := by
    intro x hx
    have hi : ContDiffAt ℝ ∞ (fun y => (systemOp R ha.1 y).inverse) x :=
      (h x hx).2.contDiffAt_map_inverse.comp x (system_smooth R ha.1).contDiffAt
    exact hi.contDiffWithinAt
  have hs : ContDiffOn ℝ ∞ (acceleration R ha.1) (ball 0 r) :=
    hp.clm_apply (source_smooth R ha.1).contDiffOn
  obtain ⟨δ,hδ,hsol⟩ := parameter_time hr hM hs hp
  refine ⟨δ,hδ,?_⟩
  intro Y hy hc j hj hJ v w hv hw hsv hsw he
  obtain ⟨u,h0,hu,hm⟩ := hsol v w hv hw
  obtain ⟨hx,hv'⟩ := frozen_smooth ha hs hp (relative_shift hR ha.1 h) hu h0 hm hsv hsw
  refine ⟨restored hc.continuous u v,restored_motion hy hc hu v hx hv' ?_,
    restored_initial hc.continuous h0⟩
  intro t ht q
  obtain ⟨habs,c,hc',he'⟩ := relative_solution hg hR ha (u t).1 w (h _ (hm t ht)).1
    (h _ (hm t ht)).2 hy hc hj hJ he hsw (position_smooth (x := fun t => (u t).1) hx ht)
  refine ⟨(habs q).1,(habs q).2,?_⟩
  change val (relative R ha.1 w (u t).1) (Y q) -
    (∫ p, val (relative R ha.1 w (u t).1) (Y p) ∂dq) = _
  rw [hc']
  exact he' q

end Local

theorem classicalRestart {Γ K φ T X} (hg : IsGreen Γ K) (hT : 0 < T)
    (hX : Classical K φ X (Ico 0 T)) (hu : UniformRegular X T) :
    ∃ S ∈ times K φ, T < S := by
  obtain ⟨α,M,j,ha,hM,hj,hb⟩ := Local.euler_data hg hX hu
  obtain ⟨δ,hδ,hsol⟩ := Local.restart_time hg ha hM
  let s := max 0 (T-δ/2)
  have hs : s ∈ Ico 0 T := ⟨le_max_left _ _,max_lt hT (sub_lt_self _ (half_pos hδ))⟩
  have ht : T < s + δ := by linarith only [show T-δ/2 ≤ s from le_max_right _ _,hδ]
  obtain ⟨hJ,v,w,hv,hw,hsv,hsw,hev,hew⟩ := hb s hs
  obtain ⟨Y,hY,hYx,hYv⟩ := hsol (X.x s) (hX.1.2.1 s hs).1 (slice_smooth hX.1.2.2.1 hs)
    j hj hJ v w hv hw hsv hsw hew
  exact extend_of_overlap hg hX hY hs ht hYx (hYv.trans hev)

end ColdSheet.Three
