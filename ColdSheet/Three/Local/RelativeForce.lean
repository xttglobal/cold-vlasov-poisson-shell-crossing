/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Relabel
import ColdSheet.Three.Local.Start
import ColdSheet.Three.Local.Frozen

/-! Force in relative coordinates. The arbitrary additive constant is
fixed by the conserved momentum of the original labels. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace ColdSheet.Three.Local

variable {α r : ℝ} {Γ K} {Y : Field} {R : Inverse α}

def response (R : Inverse α) (ha : 0 < α) (x : Jet α) : End α := (systemOp R ha x).inverse
def relative (R : Inverse α) (ha : 0 < α) := affine (acceleration R ha) (response R ha)

lemma relative_iff (R : Inverse α) (ha : 0 < α) (x w g : Jet α)
    (hi : (systemOp R ha x).IsInvertible) :
    relative R ha w x = g ↔ source R ha x + errorOp R ha x g = g - w := by
  change (systemOp R ha x).inverse (source R ha x) + (systemOp R ha x).inverse w = g ↔ _
  rw [← map_add,hi.inverse_apply_eq]
  change source R ha x + w = g - errorOp R ha x g ↔ _
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,add_right_comm]

lemma relative_shift (hR : Realizes K R) (ha : 0 < α)
    (h : ∀ x ∈ ball (0:Jet α) r, x ∈ good α ∧ (systemOp R ha x).IsInvertible)
    (x : Jet α) (hx : x ∈ ball 0 r) (w : Jet α) (a : E) :
    translate a (relative R ha w x) = relative R ha (translate a w) (translate a x) := by
  have hy : translate a x ∈ ball 0 r := by
    rw [mem_ball_zero_iff,translate_norm]
    exact mem_ball_zero_iff.mp hx
  apply Eq.symm
  rw [relative_iff R ha _ _ _ (h _ hy).2,← translate_sum hR,← map_sub]
  exact congrArg (translate a) ((relative_iff _ _ _ _ _ (h x hx).2).mp rfl)

lemma relative_solution (hg : IsGreen Γ K) (hR : Realizes K R)
    (ha : α ∈ Ioo (0:ℝ) 1) (x w : Jet α) (hx : x ∈ good α)
    (hi : (systemOp R ha.1 x).IsInvertible)
    (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) {j : ℝ} (hj : 0 < j) (hJ : ∀ p, j ≤ jac Y p)
    (hw : val w ∘ Y = F K Y) (hsw : ContDiff ℝ ∞ (val w))
    (hs : ContDiff ℝ ∞ (positions x)) :
    let Z := positions x ∘ Y
    (∀ q, 0 < jac Z q ∧ Absolute K Z q) ∧
      ∃ c : E, (∫ q, val (relative R ha.1 w x) (Y q) ∂dq) = c ∧
        ∀ q, val (relative R ha.1 w x) (Y q) - c = F K Z q := by
  intro Z
  obtain ⟨l,hl,hl'⟩ := hx
  have hp (p) := hj.trans_le (hJ p)
  have hpos (p) := hl.trans_le (hl' p)
  have hb := hy.bijective hc hp
  have ht (q) : l*j ≤ jac Z q := by
    rw [show Z = positions x ∘ Y from rfl,relabel_jac hs hc]
    exact mul_le_mul (hl' _) (hJ _) hj.le (hpos _).le
  have hZj (p) := (mul_pos hl hj).trans_le (ht p)
  have hZ := relabel_lift hy x
  have hsc : ContDiff ℝ ∞ Z := hs.comp hc
  obtain ⟨habs,hmean⟩ := force_integral hg hZ hsc (mul_pos hl hj) ht
  have hf := force_smooth hg hZ hsc hZj
  let f := F K Z ∘ Function.invFun Y
  have hfs : ContDiff ℝ ∞ f := hf.comp (smooth_inverse hc hp hb)
  have hfp : Periodic3 f := fun _ _ he =>
    Density.force_periodic hg.2.1 hZ _ _ ((hy.inv hb).proj_eq he)
  let c := ∫ q, f q - val w q ∂dq
  obtain ⟨g,he⟩ := mem_jet ha (f := fun q => f q - c)
    (fun p q e => congrArg (· - c) (hfp p q e)) (hfs.sub contDiff_const)
  have he' : val g ∘ Y = fun q => F K Z q - c := by
    funext q
    simp only [he,Function.comp_apply,f,Function.leftInverse_invFun hb.1 q]
  have hsm : ContDiff ℝ ∞ (val g) := by rw [he]; exact hfs.sub contDiff_const
  have hzero : (∫ q, val (g-w) q ∂dq) = 0 := by
    change (∫ q, val g q - val w q ∂dq) = 0
    simp only [he, sub_right_comm (f _) c]
    rw [integral_sub (integrable_dq_cont (f := fun q => f q - val w q) (hfs.continuous.sub hsw.continuous)) (integrable_const _)]
    simp [c]
  have hg' : relative R ha.1 w x = g := by
    rw [relative_iff R _ _ _ _ hi,fixed_sum,relabel_data hg ha.1 x g w hy hc hp hs hpos hw c he']
    exact hodge hg hR ha.1 (g-w) (hsm.sub hsw) hzero
  rw [hg']
  have hh (q) : val g (Y q) = F K Z q - c := congrFun he' q
  refine ⟨fun q => ⟨hZj q,habs q⟩,-c,?_,fun q => by rw [hh,sub_neg_eq_add,sub_add_cancel]⟩
  simp only [hh]
  rw [integral_sub (integrable_dq_cont hf.continuous) (integrable_const _),hmean]
  simp

end ColdSheet.Three.Local
