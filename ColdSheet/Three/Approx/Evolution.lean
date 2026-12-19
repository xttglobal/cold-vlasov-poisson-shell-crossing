/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.Post
import ColdSheet.Three.Approx.Volterra

/-! # A smooth parameter-dependent linear ODE on a half-open interval
Normalize each time interval to the unit interval. Restriction of the integral
equation to a shorter interval gives the same path by invertibility. -/
noncomputable section
open Set Filter ColdSheet.Three.Local OAI.WeakMTWGlobalSupport.SmoothCurveComposition
  OAI.WeakMTWGlobalSupport.SmoothODE
open scoped unitInterval ContDiff Topology
namespace ColdSheet.Three.Approx
variable {H Q : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {T : ℝ}

lemma solve_apply (h : H) (L : C(I,H →L[ℝ] H)) (r : I) :
    solve h L r = h + ∫ s in (0:ℝ)..(r:ℝ), L (projIcc 0 1 zero_le_one s)
      (solve h L (projIcc 0 1 zero_le_one s)) :=
  congrArg (fun u : C(I,H) => u r) ((solve_iff h L _).mp rfl)

lemma solve_scale (h : H) (L M : C(I,H →L[ℝ] H)) (a : I)
    (hm : ∀ r : I, M r = (a:ℝ) • L (a*r)) :
    solve h L a = solve h M 1 := by
  let u : C(I,H) := ⟨fun r => solve h L (a*r), (solve h L).continuous.comp
    (continuous_const.mul continuous_id)⟩
  suffices hu : u = solve h M by
    simpa [u] using congrArg (fun v : C(I,H) => v 1) hu
  rw [solve_iff]
  ext r
  let f (s : ℝ) := L (projIcc 0 1 zero_le_one s) (solve h L (projIcc 0 1 zero_le_one s))
  change solve h L (a*r) = h + ∫ s in (0:ℝ)..(r:ℝ), M (projIcc 0 1 zero_le_one s)
    (u (projIcc 0 1 zero_le_one s))
  rw [solve_apply]
  congr 1
  have hc := intervalIntegral.smul_integral_comp_mul_left f (a := 0) (b := (r:ℝ)) (a:ℝ)
  rw [mul_zero,← intervalIntegral.integral_smul] at hc
  apply hc.symm.trans
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le r.2.1]
  intro s hs
  let y : I := ⟨s,hs.1,hs.2.trans r.2.2⟩
  have he : projIcc 0 1 zero_le_one ((a:ℝ)*s) = a*y :=
    projIcc_of_mem zero_le_one (a*y).2
  unfold f
  dsimp only
  rw [he,projIcc_of_mem zero_le_one y.2,hm]
  rfl

def segmentPath : (ℝ × Q) →L[ℝ] C(I,ℝ × Q) :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun r => (p.1 * (r:ℝ),p.2),by fun_prop⟩
      map_add' := by intros; ext r <;> simp [add_mul]
      map_smul' := by intros; ext r <;> simp [mul_assoc] } 1 (by
    intro p
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro r
    change ‖(p.1 * (r:ℝ),p.2)‖ ≤ ‖p‖
    rw [Prod.norm_def,Prod.norm_def,norm_mul,Real.norm_of_nonneg r.2.1]
    exact max_le_max (mul_le_of_le_one_right (norm_nonneg _) r.2.2) le_rfl)

lemma time_mem {t : ℝ} (ht : t ∈ Ico 0 T) (r : I) : t * (r:ℝ) ∈ Ico 0 T :=
  ⟨mul_nonneg ht.1 r.2.1,(mul_le_of_le_one_right ht.1 r.2.2).trans_lt ht.2⟩

lemma segment_maps : MapsTo (segmentPath (Q := Q)) (Ico 0 T ×ˢ univ)
    (mapsIn I (Ico 0 T ×ˢ univ)) := fun _ hp r => ⟨time_mem hp.1 r,mem_univ _⟩

def coeff (L : ℝ × Q → H →L[ℝ] H) (p : ℝ × Q) : C(I,H →L[ℝ] H) :=
  p.1 • post L (segmentPath p)

def evolution (L : ℝ × Q → H →L[ℝ] H) (h : H) (t : ℝ) (q : Q) : H :=
  solve h (coeff L (t,q)) 1

variable {L : ℝ × Q → H →L[ℝ] H}

lemma coeff_apply (hl : ContDiffOn ℝ ∞ L (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T)
    (q : Q) (r : I) : coeff L (t,q) r = t • L (t*(r:ℝ),q) := by
  unfold coeff
  rw [ContinuousMap.smul_apply,post_apply hl.continuousOn
    (segment_maps (show (t,q) ∈ Ico 0 T ×ˢ univ from ⟨ht,mem_univ _⟩))]
  rfl

theorem evolution_smooth (hl : ContDiffOn ℝ ∞ L (Ico 0 T ×ˢ univ)) (h : H) :
    ContDiffOn ℝ ∞ (Function.uncurry (evolution L h)) (Ico 0 T ×ˢ univ) := by
  have hp := post_smooth_convex (K := I) ((convex_Ico (0:ℝ) T).prod convex_univ)
    ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ) hl
  have hseg := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ × Q) (F := C(I,ℝ × Q))
    (n := ∞) (segmentPath (Q := Q))
  have hc : ContDiffOn ℝ ∞ (coeff L) (Ico 0 T ×ˢ univ) :=
    contDiffOn_fst.smul (hp.comp hseg.contDiffOn segment_maps)
  exact (ContinuousMap.evalCLM ℝ (1:I) : C(I,H) →L[ℝ] H).contDiff.comp_contDiffOn
    ((solve_smooth h).comp_contDiffOn hc)

lemma evolution_eq (hl : ContDiffOn ℝ ∞ L (Ico 0 T ×ˢ univ)) (h : H) {t : ℝ}
    (ht : t ∈ Ico 0 T) (q : Q) :
    evolution L h t q = h + ∫ s in (0:ℝ)..t, L (s,q) (evolution L h s q) := by
  have he (a : I) : solve h (coeff L (t,q)) a = evolution L h (t*(a:ℝ)) q := by
    apply solve_scale
    intro r
    rw [coeff_apply hl (time_mem ht a),coeff_apply hl ht,show ((a*r:I):ℝ) = (a:ℝ)*(r:ℝ) from rfl,
      ← mul_smul,mul_assoc,mul_comm (a:ℝ) t]
  unfold evolution at *
  rw [solve_apply]
  congr 1
  have hc := intervalIntegral.smul_integral_comp_mul_left
    (fun s => L (s,q) (evolution L h s q)) (a := 0) (b := 1) t
  rw [mul_zero,mul_one,← intervalIntegral.integral_smul] at hc
  apply Eq.trans _ hc
  apply intervalIntegral.integral_congr
  rw [show ((1:I):ℝ) = 1 from rfl,uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  intro s hs
  dsimp only
  rw [projIcc_of_mem zero_le_one hs,coeff_apply hl ht,he]
  rfl

lemma evolution_zero (hl : ContDiffOn ℝ ∞ L (Ico 0 T ×ˢ univ)) (h : H) (hT : 0 < T)
    (q : Q) : evolution L h 0 q = h := by
  rw [evolution_eq hl h (left_mem_Ico.mpr hT),intervalIntegral.integral_same,add_zero]

theorem evolution_deriv (hl : ContDiffOn ℝ ∞ L (Ico 0 T ×ˢ univ)) (h : H) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (q : Q) :
    HasDerivAt (fun s => evolution L h s q) (L (t,q) (evolution L h t q)) t := by
  let f (s : ℝ) := L (s,q) (evolution L h s q)
  have hc : ContinuousOn f (Ico 0 T) :=
    (hl.continuousOn.clm_apply (evolution_smooth hl h).continuousOn).comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,mem_univ _⟩)
  have hi : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (hc.mono (show uIcc 0 t ⊆ Ico 0 T by
      rw [uIcc_of_le ht.1.le]; exact Icc_subset_Ico_right ht.2)).intervalIntegrable
  have ho := hc.mono (Ioo_subset_Ico_self (a := (0:ℝ)) (b := T))
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo ho t ht)
    (ho.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine (hd.const_add h).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact evolution_eq hl h (Ioo_subset_Ico_self hs) q

end ColdSheet.Three.Approx
