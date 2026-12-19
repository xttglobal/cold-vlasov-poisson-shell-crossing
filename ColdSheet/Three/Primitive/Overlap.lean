/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Primitive.Separate
import ColdSheet.Three.Geometry.ContactCount
import ColdSheet.Three.Weak.Taylor

/-! # The one-sided row of the overlap of two variable spatial smoothings -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Geometry

variable {χ : Potential} {X : Sheet} {T D B r κ : ℝ}

lemma bump_lintegral (hχ : Mollifier χ) (hκ : κ ∈ Ioo (0:ℝ) (1/4)) (x : E) :
    (∫⁻ z, ENNReal.ofReal (bump χ κ (z-x)) ∂dq) = 1 := by
  have hc := (bump_smooth hχ hκ).continuous
  have hi : Integrable (fun z => bump χ κ (z-x)) dq :=
    integrable_dq_cont (hc.comp (continuous_id.sub continuous_const))
  have hn (z : E) : 0 ≤ bump χ κ (z-x) :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hκ.1.le 3)) (hχ.2.1 _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  simp only [sub_eq_add_neg,integral_add_dq (f := bump χ κ) (Kernel.periodic_per _) hc,
    bump_mass hχ hκ,ENNReal.ofReal_one]

lemma overlap_slice (hχ : Mollifier χ) (hB : 0 < B)
    (hb : ∀ ε, 0 < ε → ∀ x y : E,
      |bump χ ε (x-y)| ≤ B/ε^3 ∧ (bump χ ε (x-y) ≠ 0 → td y x ≤ ε))
    (hr : 0 < r) (hκ : κ ∈ Ioo (0:ℝ) (1/4)) (hle : κ ≤ r)
    (x y : E) (hd : 0 < td (x-y) 0) :
    (∫⁻ z, ENNReal.ofReal (bump χ r (z-x)) * ENNReal.ofReal (bump χ κ (z-y)) ∂dq) ≤
      ENNReal.ofReal (4*B/r) * ENNReal.ofReal (refCost r (td (x-y) 0)) := by
  let A := ENNReal.ofReal (4*B/r) * ENNReal.ofReal (refCost r (td (x-y) 0))
  have hm : Measurable (fun z => ENNReal.ofReal (bump χ κ (z-y))) :=
    ((bump_smooth hχ hκ).continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have he : (∫⁻ z, A * ENNReal.ofReal (bump χ κ (z-y)) ∂dq) = A := by
    rw [lintegral_const_mul _ hm,bump_lintegral hχ hκ,mul_one]
  refine le_trans (lintegral_mono (fun z => ?_)) he.le
  by_cases hx : bump χ r (z-x) = 0
  · simp [hx]
  by_cases hy : bump χ κ (z-y) = 0
  · simp [hy]
  apply mul_le_mul_left
  have hu : td (x-y) 0 ≤ 2*r := by
    rw [Limit.td_sub,two_mul]
    refine (td_triangle _ z _).trans (add_le_add ((hb _ hr _ _).2 hx) ?_)
    rw [td_comm]
    exact ((hb _ hκ.1 _ _).2 hy).trans hle
  unfold A
  rw [refCost_near (by linarith only [hu,hr] : td (x-y) 0 ≤ 10*r)
    (td_le_one _ _) hd.le,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (((le_abs_self _).trans (hb _ hr _ _).1).trans ?_)
  calc
    _ = 4*B/r * ((2*r)^2)⁻¹ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (pow_pos hd 2) (pow_le_pow_left₀ hd.le hu 2) |>
        (by simpa only [one_div] using ·)) (by positivity)

def bumpPath (χ : Potential) (X : Sheet) (T r : ℝ) (γ : Trajectory) (z : ℝ × E) :=
  ENNReal.ofReal (bump χ r (z.2 - refPos X T z.1 γ))

lemma measurable_bumpPath (hχ : Mollifier χ) (hr : Regularity X (Icc 0 T)) (hT : 0 < T)
    (hr' : r ∈ Ioo (0:ℝ) (1/4)) (γ : Trajectory) : Measurable (bumpPath χ X T r γ) :=
  ((bump_smooth hχ hr').continuous.measurable.comp
    (measurable_snd.sub ((measurable_refPos hT.le hr).comp
      (measurable_fst.prodMk (measurable_const (a := γ)))))).ennreal_ofReal

private lemma refPair_pos_swap (hT : 0 < T) (hD : 0 < D) (hc : BallCount X (Icc 0 T) D)
    (hr : Regularity X (Icc 0 T)) (μ : Measure Trajectory) [IsProbabilityMeasure μ]
    (hl : μ.map label = dq) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (γ : Trajectory) :
    ∀ᵐ η ∂μ, ∀ᵐ s ∂volume.restrict (Icc a t), 0 < td (refPair X T s γ η) 0 := by
  have h := measurable_refPos hT.le hr
  have hp : Measurable (fun z : ℝ × Trajectory => refPair X T z.1 γ z.2) :=
    (h.comp (measurable_fst.prodMk (measurable_const (a := γ)))).sub h
  have hm := continuous_td.measurable.comp (hp.prodMk (measurable_const (a := (0:E))))
  apply (Measure.ae_ae_comm (p := fun s η => 0 < td (refPair X T s γ η) 0)
    (measurableSet_lt (measurable_const (a := (0:ℝ))) hm)).mp
  exact refPair_pos hT hD hc hr μ hl ha hat ht γ

private lemma overlap_path (hχ : Mollifier χ) (hr : Regularity X (Icc 0 T)) (hT : 0 < T)
    (hB : 0 < B) (hb : ∀ ε, 0 < ε → ∀ x y : E,
      |bump χ ε (x-y)| ≤ B/ε^3 ∧ (bump χ ε (x-y) ≠ 0 → td y x ≤ ε))
    (hr' : r ∈ Ioo (0:ℝ) (1/4)) (hκ : κ ∈ Ioo (0:ℝ) (1/4)) (hle : κ ≤ r)
    (γ η : Trajectory) {a t : ℝ}
    (hη : ∀ᵐ s ∂volume.restrict (Icc a t), 0 < td (refPair X T s γ η) 0) :
    (∫⁻ z, bumpPath χ X T r γ z * bumpPath χ X T κ η z ∂(volume.restrict (Icc a t)).prod dq) ≤
      ENNReal.ofReal (4*B/r) *
        ∫⁻ s in Icc a t, ENNReal.ofReal (refCost r (td (refPair X T s γ η) 0)) := by
  have hm : Measurable (fun z => bumpPath χ X T r γ z * bumpPath χ X T κ η z) :=
    (measurable_bumpPath hχ hr hT hr' γ).mul (measurable_bumpPath hχ hr hT hκ η)
  rw [lintegral_prod _ hm.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hη] with s hs
  exact overlap_slice hχ hB hb hr'.1 hκ hle (refPos X T s γ) (refPos X T s η) hs

theorem overlap_row (hχ : Mollifier χ) (hr : Regularity X (Icc 0 T)) (hT : 0 < T)
    (hD : 0 < D) (hc : BallCount X (Icc 0 T) D) :
    ∃ A L₀ : ℝ, 0 < A ∧ ∀ L : ℝ, L₀ ≤ L → ∀ μ : Measure Trajectory,
    IsProbabilityMeasure μ → μ.map label = dq → ∀ a t : ℝ, 0 ≤ a → a ≤ t → t ≤ T →
    ∀ r : Trajectory → ℝ, Measurable r → (∀ γ, r γ ∈ Icc (exp (-12*L)) (1/8)) →
    ∀ γ, (∫⁻ η, if r η ≤ r γ then ∫⁻ z, bumpPath χ X T (r γ) γ z * bumpPath χ X T (r η) η z
      ∂(volume.restrict (Icc a t)).prod dq else 0 ∂μ) ≤
      ENNReal.ofReal A * ENNReal.ofReal (L*log L) := by
  obtain ⟨B,hB,hb⟩ := bump_bound hχ
  have hC : 0 < refConstant D := by
    unfold refConstant
    have := log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  refine ⟨4*B*refConstant D,exp 1,by positivity,?_⟩
  intro L hL μ hμ hl a t ha hat ht r _ hu γ
  have hv (η) : r η ∈ Ioo (0:ℝ) (1/4) :=
    ⟨(exp_pos _).trans_le (hu η).1,(hu η).2.trans_lt (by norm_num)⟩
  have hp := (hv γ).1
  let F := fun s η => ENNReal.ofReal (refCost (r γ) (td (refPair X T s γ η) 0))
  let C := ENNReal.ofReal (4*B/r γ)
  have hbound := refPair_cost hT.le hr hD.le hc hl ha ht hL (hu γ).1 γ
  have htime := refPair_pos_swap hT hD hc hr μ hl ha hat ht γ
  refine le_trans (b := ∫⁻ η, C * (∫⁻ s in Icc a t, F s η) ∂μ) (lintegral_mono_ae ?_) ?_
  · filter_upwards [htime] with η hη
    split
    next hle => exact overlap_path hχ hr hT hB hb (hv γ) (hv η) hle γ η hη
    next => exact zero_le
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hbound _).trans_eq ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ 4*B by positivity)]
    calc
      _ = (ENNReal.ofReal (4*B/r γ)*ENNReal.ofReal (r γ)) *
            (ENNReal.ofReal (refConstant D)*ENNReal.ofReal (L*log L)) := by ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hp.ne',mul_assoc]

end ColdSheet.Three.Weak
