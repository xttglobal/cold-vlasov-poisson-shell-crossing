/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Regular
import ColdSheet.Three.Geometry.Local
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # The four-dimensional map and its derivative -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ColdSheet.Three.Geometry.Paired

abbrev Z := ℝ × E
abbrev EndZ := Z →L[ℝ] Z

def coord (i : Fin 3) : Z →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ E)

def jet (i : Fin 3) (L : Mat) (V : E) : EndZ :=
  (coord i).prod (((ContinuousLinearMap.id ℝ ℝ).smulRight V).coprod L)

lemma jet_apply (i : Fin 3) (L : Mat) (V : E) (z : Z) :
    jet i L V z = (z.2 i, z.1 • V + L z.2) := rfl

def chart (i : Fin 3) (Y : Sheet) (p : E) (z : Z) : Z :=
  (z.2 i, gap Y z.1 z.2 p)

def derivative (i : Fin 3) (Y : Sheet) (p : E) (z : Z) : EndZ :=
  jet i (A Y z.1 z.2) (Y.v z.1 z.2 - Y.v z.1 p)

variable {i : Fin 3} {X Y : Sheet} {w : Window} {t : ℝ} {p : E}

lemma chart_cont (hy : MapClass X Y w t) (i : Fin 3) (p : E) :
    ContinuousOn (chart i Y p) (w.interval t ×ˢ univ) := by
  have hx := regularity_continuousOn_x hy.2.1
  have hc : Continuous (fun z : Z => (z.1,p)) := continuous_fst.prodMk continuous_const
  exact (coord i).continuous.continuousOn.prodMk (hx.sub
    (hx.comp hc.continuousOn (fun z hz => ⟨hz.1,mem_univ _⟩)))

lemma chart_strict (hy : MapClass X Y w t) (i : Fin 3) (p : E)
    (z : Z) (hz : z.1 ∈ Ioo w.start t) :
    HasStrictFDerivAt (chart i Y p) (derivative i Y p z) z := by
  let v := fun (s : ℝ) (u : E) =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (Y.v s u - Y.v s p)
  have hs : ∀ᶠ x : Z in 𝓝 z, x.1 ∈ Ioo w.start t :=
    continuousAt_fst (Ioo_mem_nhds hz.1 hz.2)
  have hd : ∀ᶠ x : Z in 𝓝 z, HasFDerivAt (fun s => gap Y s x.2 p) (v x.1 x.2) x.1 := by
    filter_upwards [hs] with x h
    have htime := (hy.2.1.1 x.1 (Ioo_subset_Icc_self h)).2.2
    exact ((htime x.2).sub (htime p)).hasDerivAt (Icc_mem_nhds h.1 h.2) |>.hasFDerivAt
  have hd' : ∀ᶠ x : Z in 𝓝 z,
      HasFDerivAt (fun u => gap Y x.1 u p) (A Y x.1 x.2) x.2 := by
    filter_upwards [hs] with x h
    exact ((hy.2.1.2.1 x.1 (Ioo_subset_Icc_self h) x.2).hasFDerivAt).sub_const _
  have hv := regularity_continuousOn_v hy.2.1
  have hn : w.interval t ×ˢ (univ : Set E) ∈ 𝓝 z :=
    prod_mem_nhds (Icc_mem_nhds hz.1 hz.2) univ_mem
  have hc : Continuous (fun z : Z => (z.1,p)) := continuous_fst.prodMk continuous_const
  have hvp := hv.comp hc.continuousOn (s := w.interval t ×ˢ univ)
    (fun z hz => ⟨hz.1,mem_univ _⟩)
  have hcv : ContinuousAt (Function.uncurry v) z :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)).continuous.continuousAt).comp
      ((hv.sub hvp).continuousAt hn)
  have ha := hy.2.1.2.2.1.continuousAt hn
  have hgap := hasStrictFDerivAt_uncurry_coprod (f := fun s u => gap Y s u p)
    (f₁ := v) (f₂ := A Y) hd hd' hcv ha
  exact (coord i).hasStrictFDerivAt.prodMk hgap

def det (D : EndZ) : ℝ := |D.toLinearMap.det|

lemma det_pos_iff {D : EndZ} : 0 < det D ↔ Function.Injective D := by
  rw [det, abs_pos, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot]
  rfl

lemma chart_open (hy : MapClass X Y w t) (z : Z) (hz : z.1 ∈ Ioo w.start t)
    (hinj : Function.Injective (derivative i Y p z)) :
    map (chart i Y p) (𝓝 z) = 𝓝 (chart i Y p z) := by
  refine (chart_strict hy i p z hz).map_nhds_eq_of_surj ?_
  exact LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective (f := (derivative i Y p z).toLinearMap)).mp hinj)

lemma det_scale (i : Fin 3) (L : Mat) (V : E) (r : ℝ) :
    det (jet i L (r • V)) = |r| * det (jet i L V) := by
  let S := LinearMap.prodMap (r • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (LinearMap.id : E →ₗ[ℝ] E)
  have he : (jet i L (r • V)).toLinearMap = (jet i L V).toLinearMap.comp S := by
    apply LinearMap.ext
    intro z
    change (z.2 i,z.1 • r • V + L z.2) = (z.2 i,(r*z.1) • V + L z.2)
    rw [mul_smul,smul_comm r z.1]
  have hd : S.det = r := by
    rw [show S = LinearMap.prodMap (r • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      (LinearMap.id : E →ₗ[ℝ] E) from rfl,LinearMap.det_prodMap,
      LinearMap.det_smul,Module.finrank_self,pow_one,LinearMap.det_id,LinearMap.det_id,mul_one,mul_one]
  rw [det,he,LinearMap.det_comp,hd,abs_mul,mul_comm]
  rfl

end ColdSheet.Three.Geometry.Paired
