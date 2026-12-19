/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Frozen
import ColdSheet.Three.Before.Compact

/-! Restore the conserved mean velocity in the original coordinates. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace ColdSheet.Three.Local

variable {α T : ℝ} {Y : Field} {K : Field}

def average (hc : Continuous Y) : Jet α →L[ℝ] E := by
  have hi (x : Jet α) : Integrable (fun q => val x (Y q)) dq :=
    integrable_dq_cont (x.val.1.continuous.comp hc)
  refine LinearMap.mkContinuous
    { toFun := fun x => ∫ q, val x (Y q) ∂dq
      map_add' := fun x y => integral_add (hi x) (hi y)
      map_smul' := fun c x => integral_smul c (fun q => val x (Y q)) }
    1 (fun x => ?_)
  rw [one_mul]
  refine le_trans (norm_integral_le_of_norm_le (integrable_const (μ := dq) ‖x‖) ?_) (by simp)
  exact Eventually.of_forall fun q => (x.val.1.norm_coe_le_norm (Y q)).trans (le_max_left _ _)

def centered (hc : Continuous Y) (q : E) : Jet α →L[ℝ] E := eval (Y q) - average hc

def restored (hc : Continuous Y) (u : ℝ → State α) (v : Jet α) : Sheet :=
  ⟨fun t q => Y q + (centered hc q (u t).1 + t • average hc v),
   fun t q => centered hc q (u t).2 + average hc v⟩

variable {u : ℝ → State α} {v : Jet α} {L : Jet α → Jet α}

lemma restored_eq (hc : Continuous Y) (u : ℝ → State α) (v : Jet α) (t : ℝ) :
    (restored hc u v).x t = fun q => positions (u t).1 (Y q) + (t • average hc v - average hc (u t).1) := by
  funext q
  change Y q + (val (u t).1 (Y q) - average hc (u t).1 + t • average hc v) =
    Y q + val (u t).1 (Y q) + (t • average hc v - average hc (u t).1)
  abel

lemma restored_initial (hc : Continuous Y) (h0 : u 0 = (0,v)) :
    (restored hc u v).x 0 = Y ∧ (restored hc u v).v 0 = val v ∘ Y := by
  constructor
  · funext q
    simp [restored,h0]
  · funext q
    change centered hc q (u 0).2 + average hc v = _
    rw [h0,centered,ContinuousLinearMap.sub_apply,sub_add_cancel]
    rfl

lemma position_smooth {x : ℝ → Jet α}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × E => translate p.2 (x p.1)) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (positions (x t)) := by
  have hz := h.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have hh := (eval (α := α) 0).contDiff.comp hz
  change ContDiff ℝ ∞ (fun p : E => val (x t) (0+p)) at hh
  simp only [zero_add] at hh
  exact contDiff_id.add hh

lemma centered_smooth (hc : ContDiff ℝ ∞ Y) {x : ℝ → Jet α}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × E => translate p.2 (x p.1)) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => centered hc.continuous p.2 (x p.1)) (Icc 0 T ×ˢ univ) := by
  let S : Set (ℝ × E) := Icc 0 T ×ˢ univ
  have hv := h.comp (f := fun p : ℝ × E => (p.1,Y p.2))
    (contDiffOn_fst.prodMk (hc.comp_contDiffOn contDiffOn_snd))
    (show MapsTo (fun p : ℝ × E => (p.1,Y p.2)) S S from fun _ hp => ⟨hp.1,mem_univ _⟩)
  have hv' := (eval (α := α) 0).contDiff.comp_contDiffOn hv
  change ContDiffOn ℝ ∞ (fun p : ℝ × E => val (x p.1) (0 + Y p.2)) S at hv'
  simp only [zero_add] at hv'
  have hz := h.comp (f := fun p : ℝ × E => (p.1,(0:E)))
    (contDiffOn_fst.prodMk contDiffOn_const)
    (show MapsTo (fun p : ℝ × E => (p.1,(0:E))) S S from fun _ hp => ⟨hp.1,mem_univ _⟩)
  change ContDiffOn ℝ ∞ (fun p : ℝ × E => translate 0 (x p.1)) S at hz
  simp only [translate_zero] at hz
  exact hv'.sub ((average hc.continuous).contDiff.comp_contDiffOn hz)

theorem restored_motion (hy : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hu : Soft.Solves (rhs L) T u) (v : Jet α)
    (hx : ContDiffOn ℝ ∞ (fun p : ℝ × E => translate p.2 (u p.1).1) (Icc 0 T ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (fun p : ℝ × E => translate p.2 (u p.1).2) (Icc 0 T ×ˢ univ))
    (hf : ∀ t ∈ Icc 0 T, ∀ q, let Z := positions (u t).1 ∘ Y
      0 < jac Z q ∧ Absolute K Z q ∧ centered hc.continuous q (L (u t).1) = F K Z q) :
    LocalMotion K (restored hc.continuous u v) T := by
  have hsub : Ico (0:ℝ) T ×ˢ (univ : Set E) ⊆ Icc 0 T ×ˢ univ :=
    Set.prod_mono Ico_subset_Icc_self Subset.rfl
  have hl (t) (q p : E) : (restored hc.continuous u v).x t q - (restored hc.continuous u v).x t p =
      positions (u t).1 (Y q) - positions (u t).1 (Y p) := by
    rw [restored_eq,add_sub_add_right_eq_sub]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    refine ⟨?_,?_,fun q => ?_⟩
    · intro p q h
      simp only [restored,centered,ContinuousLinearMap.sub_apply]
      have he : eval (Y p) (u t).1 = eval (Y q) (u t).1 := val_periodic _ _ _ (hy.proj_eq h)
      rw [he,add_sub_right_comm (Y p),add_sub_right_comm (Y q)]
      exact congrArg (· + _) (hy p q h)
    · intro p q h
      have he : eval (Y p) (u t).2 = eval (Y q) (u t).2 := val_periodic _ _ _ (hy.proj_eq h)
      simp only [restored,centered,ContinuousLinearMap.sub_apply,he]
    · have hd := ((centered hc.continuous q).comp (ContinuousLinearMap.fst ℝ (Jet α) (Jet α))).hasFDerivAt
        |>.comp_hasDerivWithinAt t (hu t (Ico_subset_Icc_self ht))
      have hl' : HasDerivAt (fun s : ℝ => s • average hc.continuous v) (average hc.continuous v) t :=
        by simpa only [one_smul] using (hasDerivAt_id' t).smul_const (average hc.continuous v)
      exact ((hd.add hl'.hasDerivWithinAt).const_add (Y q)).mono Ico_subset_Icc_self
  · exact ((hc.comp_contDiffOn contDiffOn_snd).add ((centered_smooth hc (x := fun t => (u t).1) hx).add
      (contDiffOn_fst.smul contDiffOn_const))).mono hsub
  · exact ((centered_smooth hc (x := fun t => (u t).2) hv).add contDiffOn_const).mono hsub
  · intro t ht q
    obtain ⟨_,ha,he⟩ := hf t (Ico_subset_Icc_self ht) q
    unfold Absolute F
    simp_rw [hl]
    refine ⟨ha,?_⟩
    rw [← show centered hc.continuous q (L (u t).1) = ∫ p, K (positions (u t).1 (Y q) -
      positions (u t).1 (Y p)) ∂dq from he]
    have hd := ((centered hc.continuous q).comp (ContinuousLinearMap.snd ℝ (Jet α) (Jet α))).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hu t (Ico_subset_Icc_self ht))
    exact (hd.add_const (average hc.continuous v)).mono Ico_subset_Icc_self
  · intro t ht q
    rw [J,A,restored_eq,fderiv_add_const]
    exact (hf t (Ico_subset_Icc_self ht) q).1

end ColdSheet.Three.Local
