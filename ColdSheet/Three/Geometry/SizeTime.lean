/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.DecayGrade
import ColdSheet.Three.Geometry.SizeSlice

/-! # The directional operator on shrinking windows -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Geometry

variable {K : Field} {Γ χ φ : Potential} {X Y : Sheet} {w : Window}
  {s t τ ε M Q R C β ρ D P σ T : ℝ}

def sizeCost (T Q D R P β ρ : ℝ) :=
  T*Q*(ρ^β*D+ρ) + R*Q*ρ^4 + (R*Q+1)*ρ^β*P

lemma choose_size (T Q D R P : ℝ) (hb : 0 < β) (hσ : 0 < σ) :
    ∃ ρ : ℝ, 0 < ρ ∧ sizeCost T Q D R P β ρ ≤ σ := by
  have hc : Continuous (sizeCost T Q D R P β) := by
    have h : Continuous (fun x : ℝ => x^β) :=
      continuous_id.rpow_const (fun _ => Or.inr hb.le)
    unfold sizeCost
    exact ((continuous_const.mul ((h.mul continuous_const).add continuous_id)).add
      (continuous_const.mul (continuous_id.pow 4))).add
      ((continuous_const.mul h).mul continuous_const)
  have hz : sizeCost T Q D R P β 0 = 0 := by simp [sizeCost,Real.zero_rpow hb.ne']
  have ht := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt,hz] at ht
  have hpos : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,h⟩ := (hpos.and (ht.eventually (gt_mem_nhds hσ))).exists
  exact ⟨ρ,hρ,h.le⟩

lemma dir_integrable {G : Field} (hg : ContDiff ℝ 1 G)
    (hy : MapClass X Y w t) (hs : s ∈ w.interval t) (p v : E) :
    Integrable (dirTerm G Y v s p) dq := by
  have hl := hy.2.1.2.1 s hs
  have ha := (hy.2.2.2.2.2.2 s hs).1
  have hA := continuous_of_holder (hy.2.2.2.1.trans_le ha.1) (hy.2.2.2.2.2.2 s hs).2.2.2.1
  have hu : Continuous (direction Y v s) := hA.clm_apply continuous_const
  have hd : Continuous (fun u => fderiv ℝ G (Y.x s p - Y.x s u)) :=
    (hg.continuous_fderiv one_ne_zero).comp (continuous_const.sub hl.continuous)
  exact integrable_dq_cont (hd.clm_apply (continuous_const.sub hu))

lemma dir_integral_cost (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hy : MapClass X Y w t) (hε : ε ∈ Ioo (0:ℝ) (1/4)) (hb : 0 < β)
    (hmin : β+β ≤ w.aMin) (hmax : w.BStar ≤ Q) (hρ : 0 < ρ) (hh : w.h ≤ ρ^4)
    (hM : 0 ≤ M) (hC : 0 < C) (hR : 0 < R) (hQ : 0 ≤ Q)
    (hL : ∀ s ∈ w.interval t, (∀ u, ‖A Y s u‖ ≤ M) ∧
      ∀ p q, td (Y.x s p) (Y.x s q) ≤ M*td p q)
    (hr : ∀ s ∈ w.interval t,
      (∀ u, (jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0) ∧ ‖recover (A Y s u)‖ ≤ R) ∧
      ∀ u v, ‖recover (A Y s u)-recover (A Y s v)‖ ≤ R * ‖A Y s u-A Y s v‖)
    (hdef : ∀ s ∈ w.interval t, ∀ p q, td (Y.x s q) (Y.x s p) ≤ ε →
      ‖contactDefect (A Y s q) (A Y s p)‖ ≤ (ρ^β)^2)
    (hK : ∀ x r, 0 < r → r ≤ ε + td x 0 →
      ‖softened K χ ε x‖ ≤ C/r^2 ∧ ‖fderiv ℝ (softened K χ ε) x‖ ≤ C/r^3)
    (p v : E)
    (hgrade : Integrable (fun z => graded (β+β) 1 (radii Y ε p p z)) (winMeasure w t))
    (hsmall : (∫ z, graded (β+β) 1 (radii Y ε p p z) ∂winMeasure w t) ≤ ρ^β*D+ρ)
    (hprof : (∫ z, profile β 1 χ ε Y p z ∂winMeasure w t) ≤ P) :
    ‖linearForce (softened K χ ε) Y (direction Y v) w t (fun _ => 1) p‖ ≤
      sizeCost (tanCost M (C*(1+M)) R Q) Q D R P β ρ * ‖v‖ := by
  let G := softened K χ ε
  have hG : ContDiff ℝ 1 G := ((softBounds hg hχ).1 ε hε.1).of_le (by simp)
  let T := tanCost M (C*(1+M)) R Q
  have hT : 0 < T := tanCost_pos hM (by positivity) hR hQ
  have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.le.trans (by norm_num)⟩
  have hi := profile_integrable hχ hε hb hy p 1
  have hh' := nested_bound (v := fun s => dirTerm G Y v s p)
    (a := fun s => tangential G (Y.x s) (direction Y v s) p)
    (R := T*(Q*‖v‖)) (B := R*Q*‖v‖) (S := (R*Q+1)*ρ^β*‖v‖)
    hy (by positivity) hgrade hi
  have hbase : ‖∫ s in w.interval t, ∫ u, dirTerm G Y v s p u ∂dq‖ ≤
      T*(Q*‖v‖)*(ρ^β*D+ρ) + R*Q*‖v‖*ρ^4 + (R*Q+1)*ρ^β*‖v‖*P := by
    refine (hh' ?_).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hsmall (by positivity)) (mul_le_mul_of_nonneg_left hh (by positivity)))
      (mul_le_mul_of_nonneg_left hprof (by positivity)))
    intro s hs
    have ht := dir_tan_size hG (softened_periodic hg.2.1 χ ε) hy hs (add_pos hb hb)
      hmin hmax hM hC.le hR.le hQ he (hL s hs).1 (hL s hs).2 (hr s hs).1 (hr s hs).2 hK p v
    exact ⟨dir_integrable hG hy hs p v,ht.1,ht.2,dir_contact_size hg hχ hε hy hs hb
      hmin hmax hR.le hQ (by positivity) (hr s hs).1 (hdef s hs) p v⟩
  simp only [linearForce,one_smul]
  exact hbase.trans_eq (by unfold T sizeCost; ring)

end ColdSheet.Three.Geometry
