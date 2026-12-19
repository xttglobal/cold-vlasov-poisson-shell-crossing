/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Soft.Propagate
import ColdSheet.Three.Soft.Force
import ColdSheet.Three.Sheet.ParticleODE

/-! Changing only the observer commutes with evolution, both when copying
one source and when translating by a period. -/
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff NNReal
namespace ColdSheet.Three.Soft

abbrev Motion := State × State
def initial (v : C(E,E)) (q : E) : Motion :=
  ((⟨Subtype.val,continuous_subtype_val⟩,q), (v.comp ⟨Subtype.val,continuous_subtype_val⟩,v q))

def rhs (k : C(E,E)) (z : Motion) : Motion := (z.2, accel k z.1)

variable {k v : C(E,E)} {T : ℝ} {u : E → ℝ → Motion}

theorem initial_smooth (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (initial v) :=
  (contDiff_const.prodMk contDiff_id).prodMk (contDiff_const.prodMk hv)

theorem rhs_smooth (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (rhs k) :=
  contDiff_snd.prodMk ((accel_smooth hk).comp contDiff_fst)

theorem family_exists {L : ℝ≥0} {B : ℝ} (hl : LipschitzWith L k) (hB : 0 ≤ B)
    (hb : ∀ z, ‖k z‖ ≤ B) (v : C(E,E)) (hT : 0 ≤ T) :
    ∃ u : E → ℝ → Motion, (∀ q, u q 0 = initial v q) ∧ ∀ q, Solves (rhs k) T (u q) := by
  have h (q : E) : ∃ w : ℝ → Motion, w 0 = initial v q ∧ Solves (rhs k) T w := by
    obtain ⟨x,y,hx,hy,hd⟩ := Sheet.newton_exists hT hB (by positivity : 0 ≤ 2*(L:ℝ))
      (accel_bound hB hb) (accel_lip hl) (initial v q).1 (initial v q).2
    exact ⟨fun t => (x t,y t), Prod.ext hx hy, fun t ht => (hd t ht).1.prodMk (hd t ht).2⟩
  choose u h0 hd using h
  exact ⟨u,h0,hd⟩

def read (p : Box) : State →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ Source E).prod ((ContinuousMap.evalCLM ℝ p).comp
    (ContinuousLinearMap.fst ℝ Source E))

def sample (p : Box) : Motion →L[ℝ] Motion :=
  ((read p).comp (ContinuousLinearMap.fst ℝ State State)).prod
    ((read p).comp (ContinuousLinearMap.snd ℝ State State))

theorem sample_rhs (k : C(E,E)) (p : Box) (z : Motion) :
    sample p (rhs k z) = rhs k (sample p z) := rfl

theorem sample_solves {w : ℝ → Motion} (hw : Solves (rhs k) T w) (p : Box) :
    Solves (rhs k) T (fun t => sample p (w t)) :=
  fun t ht => (sample p).hasFDerivAt.comp_hasDerivWithinAt t (hw t ht)

theorem source_eq (hk : ContDiff ℝ ∞ k) (h0 : ∀ q, u q 0 = initial v q)
    (hu : ∀ q, Solves (rhs k) T (u q)) (q : E) (p : Box) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (u q t).1.1 p = (u p t).1.2 := by
  have h : sample p (u q 0) = u p 0 := by rw [h0,h0]; rfl
  have he := (sample_solves (hu q) p).unique (hu p) (rhs_smooth hk) h ht
  exact congrArg (fun z : Motion => z.1.2) he

def shift (d : E) : Motion := ((0,d),0)

theorem shift_rhs (hp : Periodic3 k) {d : E} (hd : proj d = 0) (z : Motion) :
    rhs k (z + shift d) = rhs k z := by
  have h : observe k (z.1.1,z.1.2+d) = observe k z.1 := by
    rw [observe_apply,observe_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
      hp _ _ (by dsimp only; rw [proj_sub,proj_sub,proj_add,hd,add_zero]))
  simp only [rhs, accel, shift, Prod.fst_add, Prod.snd_add, add_zero, show z.1 + (0,d) = (z.1.1,z.1.2+d) from
    Prod.ext (add_zero _) rfl, h]

theorem shift_solves {w : ℝ → Motion} (hw : Solves (rhs k) T w)
    (hp : Periodic3 k) {d : E} (hd : proj d = 0) :
    Solves (rhs k) T (fun t => w t + shift d) := by
  intro t ht
  rw [shift_rhs hp hd]
  exact (hw t ht).add_const _

theorem shift_eq (hk : ContDiff ℝ ∞ k) (hp : Periodic3 k) (hv : Periodic3 v)
    (h0 : ∀ q, u q 0 = initial v q) (hu : ∀ q, Solves (rhs k) T (u q))
    {q r : E} (he : proj q = proj r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u q t + shift (r-q) = u r t := by
  have hd : proj (r-q) = 0 := by rw [proj_sub,he,sub_self]
  have h : u q 0 + shift (r-q) = u r 0 := by
    rw [h0,h0]
    apply Prod.ext
    · apply Prod.ext
      · exact add_zero _
      · change q + (r-q) = r
        abel
    · change (initial v q).2 + 0 = (initial v r).2
      rw [add_zero, initial, initial, hv q r he]
  exact (shift_solves (hu q) hp hd).unique (hu r) (rhs_smooth hk) h ht

end ColdSheet.Three.Soft
