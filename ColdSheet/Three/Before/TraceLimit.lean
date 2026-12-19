/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.RawLimit
import ColdSheet.Three.Before.ContactLimit
import ColdSheet.Three.Before.StaticTangent

/-! # Reconstruction of the static force derivative -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.BeforeTime
open Geometry

variable {K Y G : Field} {Γ χ : Potential}

def normalPart (Y : Field) (p v u : E) :=
  contact (fderiv ℝ Y u) (U Y v p-U Y v u)

def totalPart (G Y : Field) (p v : E) :=
  (∫ u, tangential G Y (U Y v) p u ∂dq) + ∫ u, normalPart Y p v u ∂dq

lemma rec_cont (hc : ContDiff ℝ ∞ Y) (hj : ∀ u, 0 < ColdSheet.Three.jac Y u) :
    Continuous (fun u => recover (fderiv ℝ Y u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have ha : Geometry.jac (fderiv ℝ Y u) = 0 → fderiv ℝ Geometry.jac (fderiv ℝ Y u) ≠ 0 :=
    fun he => False.elim ((hj u).ne' he)
  exact (recover_smooth ha).continuousAt.comp (hc.continuous_fderiv (by simp)).continuousAt

lemma normal_cont (hc : ContDiff ℝ ∞ Y) (hj : ∀ u, 0 < ColdSheet.Three.jac Y u) (p v : E) :
    Continuous (normalPart Y p v) := by
  have hu : Continuous (U Y v) := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((rec_cont hc hj).clm_apply
    (continuous_const (y := ((0,0,1) : DataSpace)))).clm_apply (continuous_const.sub hu)

lemma tangent_int (hc : ContDiff ℝ ∞ Y) (hj : ∀ u, 0 < ColdSheet.Three.jac Y u)
    (hg : ContDiff ℝ ∞ G) (p v : E) :
    Integrable (tangential G Y (U Y v) p) dq := by
  have hu : Continuous (U Y v) := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integrable_dq_cont (tan_cont (rec_cont hc hj) (continuous_const.sub hu)
    (row_cont (hg.of_le (by simp)) (hc.of_le (by simp)) p))

theorem total_limit (hg : IsGreen Γ K) (hχ : Mollifier χ) (hy : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hj : ∀ u, 0 < ColdSheet.Three.jac Y u) (p v : E) :
    Tendsto (fun ε => totalPart (softened K χ ε) Y p v) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (F K Y) p v)) := by
  have hn := normal_cont hc hj p v
  have hnp : Periodic3 (normalPart Y p v) := fun a b h => by
    simp only [normalPart,U,hy.periodic_deriv a b h]
  have hn0 : normalPart Y p v p = 0 := by rw [normalPart,sub_self,map_zero]
  have ht := (raw_limit hg hχ hy hc hj v p).add (label_bump_zero hχ hy hc hj hn hnp hn0)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with ε he
  let G := softened K χ ε
  have hG := (softBounds hg hχ).1 _ he.1
  have h₁ := tangent_int hc hj hG p v
  have h₂ := integrable_dq_cont hn
  have h₃ : Integrable (fun u => bump χ ε (Y p-Y u) • normalPart Y p v u) dq :=
    integrable_dq_cont (((bump_smooth hχ he).continuous.comp (continuous_const.sub hc.continuous)).smul hn)
  have hraw (u) : fderiv ℝ G (Y p-Y u) (U Y v p-U Y v u) =
      tangential G Y (U Y v) p u + normalPart Y p v u -
        bump χ ε (Y p-Y u) • normalPart Y p v u := by
    have hd := soft_tensor hg hχ he (L := fderiv ℝ Y u)
      (fun hz => False.elim ((hj u).ne' hz)) (Y p-Y u)
    change fderiv ℝ G (Y p-Y u) = _ at hd
    unfold tangential normalPart
    conv_lhs => rw [hd]
    simp only [add_apply,smul_apply,sub_smul,one_smul,row,G]
    abel
  change raw G Y v p + _ = totalPart G Y p v
  unfold raw totalPart
  simp_rw [hraw]
  rw [integral_sub (f := fun u => tangential G Y (U Y v) p u + normalPart Y p v u)
    (h₁.add h₂) h₃,integral_add h₁ h₂,sub_add_cancel]

end ColdSheet.Three.BeforeTime
