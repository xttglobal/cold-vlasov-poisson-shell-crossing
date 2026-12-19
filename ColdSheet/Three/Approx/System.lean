/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.Evolution
import ColdSheet.Three.Approx.Frame
import ColdSheet.Three.Density.DirectionLimit

/-! # Linear wave evolution in the material frame
Write D = A W. The system for (W, μ) is linear with smooth coefficients,
and the i-th coordinate of W is the scalar contrast. -/
noncomputable section
open Set Filter ColdSheet.Three.Density ColdSheet.Three.Geometry
open scoped Topology ContDiff RealInnerProductSpace
namespace ColdSheet.Three.Approx
variable {Γ φ : Potential} {K : Field} {X : Sheet} {t T : ℝ}

abbrev State := E × ℝ
def normalRate (X : Sheet) (i : Fin 3) (t : ℝ) (q : E) :=
  (J X t q * ‖waveNormal X i t q‖^2)⁻¹

def normalColumn (i : Fin 3) : State →L[ℝ] State :=
  (ContinuousLinearMap.inr ℝ E ℝ).comp ((coord i).comp (ContinuousLinearMap.fst ℝ E ℝ))

def system (X : Sheet) (i : Fin 3) (z : ℝ × E) : State →L[ℝ] State :=
  (ContinuousLinearMap.inl ℝ E ℝ).comp
    ((ContinuousLinearMap.snd ℝ E ℝ).smulRight (normalLabel X i z.1 z.2)) +
    normalRate X i z.1 z.2 • normalColumn i

lemma system_apply (X : Sheet) (i : Fin 3) (t : ℝ) (q : E) (v : State) :
    system X i (t,q) v = (v.2 • normalLabel X i t q,v.1 i * normalRate X i t q) := by
  change (v.2 • normalLabel X i t q + normalRate X i t q • (0:E),
    (0:ℝ) + normalRate X i t q * v.1 i) = _
  rw [smul_zero,add_zero,zero_add,mul_comm]

lemma rate_smooth (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (Function.uncurry (normalRate X i)) (Ico 0 T ×ˢ univ) := by
  have hs : ContDiffOn ℝ ∞ (fun z : ℝ × E => ‖waveNormal X i z.1 z.2‖^2)
      (Ico 0 T ×ˢ univ) := (normal_smooth hx i).norm_sq ℝ
  exact ((smooth_jacobian hx.1).mul hs).inv fun z hz =>
    (mul_pos (hx.2 _ hz.1 _) (normal_pos hx hz.1 i z.2)).ne'

lemma system_smooth (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (system X i) (Ico 0 T ×ˢ univ) :=
  (contDiffOn_const.clm_comp (contDiffOn_const.smulRight (normalLabel_smooth hx i))).add
    ((rate_smooth hx i).smul contDiffOn_const)

lemma system_periodic (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (i : Fin 3) :
    Periodic3 (fun q => system X i (t,q)) := by
  intro p q h
  have ha : A X t p = A X t q := lift_deriv (hx.1.2.1 t ht).1 _ _ h
  dsimp only [system,normalLabel,normalRate,J]
  rw [normal_periodic hx ht i p q h,ha]

def state (X : Sheet) (i : Fin 3) := evolution (system X i) (0,1)
def amplitude (X : Sheet) (i : Fin 3) (t : ℝ) (q : E) := (state X i t q).1
def gain (X : Sheet) (i : Fin 3) (t : ℝ) (q : E) := (state X i t q).2
def contrast (X : Sheet) (i : Fin 3) (q : E) (t : ℝ) := amplitude X i t q i

lemma state_smooth (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (Function.uncurry (state X i)) (Ico 0 T ×ˢ univ) :=
  evolution_smooth (system_smooth hx i) _

lemma state_initial (hx : Classical K φ X (Ico 0 T)) (hT : 0 < T) (i : Fin 3) (q : E) :
    amplitude X i 0 q = 0 ∧ gain X i 0 q = 1 := by
  have he : state X i 0 q = (0,1) := evolution_zero (system_smooth hx i) _ hT _
  simp only [amplitude,gain,he,and_self]

lemma state_periodic (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (i : Fin 3) :
    Periodic3 (state X i t) := by
  intro p q h
  have he : coeff (system X i) (t,p) = coeff (system X i) (t,q) := by
    ext1 r
    rw [coeff_apply (system_smooth hx i) ht,coeff_apply (system_smooth hx i) ht]
    exact congrArg (fun L : State →L[ℝ] State => t • L) (system_periodic hx (time_mem ht r) i p q h)
  unfold state evolution
  rw [he]

lemma state_deriv (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ioo 0 T) (i : Fin 3) (q : E) :
    HasDerivAt (fun s => amplitude X i s q) (gain X i t q • normalLabel X i t q) t ∧
    HasDerivAt (fun s => gain X i s q) (contrast X i q t * normalRate X i t q) t := by
  have h := evolution_deriv (system_smooth hx i) ((0,1) : State) ht q
  rw [system_apply] at h
  exact ⟨(ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h⟩

lemma rate_pos (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (i : Fin 3) (q : E) :
    0 < normalRate X i t q :=
  inv_pos.mpr (mul_pos (hx.2 _ ht _) (normal_pos hx ht i q))

lemma contrast_deriv (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ioo 0 T) (i : Fin 3) (q : E) :
    HasDerivAt (contrast X i q) (gain X i t q * ‖waveNormal X i t q‖^2) t := by
  have h := (coord i).hasFDerivAt.comp_hasDerivAt t (state_deriv hx ht i q).1
  rw [map_smul,smul_eq_mul] at h
  rw [← normal_sq hx (Ioo_subset_Ico_self ht)]
  exact h

lemma state_time (hx : Classical K φ X (Ico 0 T)) (i : Fin 3) (q : E) :
    ContinuousOn (fun t => ‖waveNormal X i t q‖^2) (Ico 0 T) ∧
    ContinuousOn (contrast X i q) (Ico 0 T) ∧
    ContinuousOn (fun t => gain X i t q) (Ico 0 T) := by
  have hc := BeforeTime.cont_time (state_smooth hx i).continuousOn q
  have hn := BeforeTime.cont_time (normal_smooth hx i).continuousOn q
  exact ⟨hn.norm.pow 2,(PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn hc.fst,
    hc.snd⟩

theorem gain_ge_one (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (i : Fin 3) (q : E) :
    1 ≤ gain X i t q := by
  have hi : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have ho : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  obtain ⟨_,hb,hm⟩ := state_time hx i q
  obtain ⟨ha,hg⟩ := state_initial hx (ht.1.trans_lt ht.2) i q
  have h0 : contrast X i q 0 = 0 := by rw [contrast,ha]; rfl
  exact gain_nonnegative (P := fun s => ‖waveNormal X i s q‖^2)
    (Q := fun s => normalRate X i s q) (hb.mono hi) (hm.mono hi) h0 hg
    (fun _ _ => sq_nonneg _) (fun _ hs => (rate_pos hx (Ioo_subset_Ico_self (ho hs)) i q).le)
    (fun _ hs => contrast_deriv hx (ho hs) i q) (fun _ hs => (state_deriv hx (ho hs) i q).2)
    t (right_mem_Icc.mpr ht.1)

end ColdSheet.Three.Approx
