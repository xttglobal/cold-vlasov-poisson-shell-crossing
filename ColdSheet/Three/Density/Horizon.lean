/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Flow
import ColdSheet.Three.Density.Reference

/-! # The remaining time after a large compression

A classical solution with vanishing minimum Jacobian must at some earlier
positive time have arbitrarily negative velocity divergence. This is an
open condition at that one time. The scalar focusing estimate then limits
the remaining lifetime of any nearby classical solution. -/
noncomputable section
open Set Filter Real ColdSheet.Rank2 ColdSheet.Rank2.LabelFlow
open scoped Topology ContDiff
namespace ColdSheet.Three.Density

def divergenceAt (B W : Mat) := (coords W * (coords B)⁻¹).trace

lemma continuous_coords : Continuous coords := by
  apply continuous_matrix
  intro i j
  simp_rw [coords_apply]
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
    (continuous_id.clm_apply continuous_const)

lemma divergence_formula (B W : Mat) :
    divergenceAt B W = (coords W * (coords B).adjugate).trace / (coords B).det := by
  unfold divergenceAt
  rw [Matrix.inv_def,Matrix.mul_smul,Matrix.trace_smul,Ring.inverse_eq_inv',smul_eq_mul,
    div_eq_mul_inv,mul_comm]

lemma continuous_divergenceAt {B W : Mat} (hb : 0 < B.det) :
    ContinuousAt (Function.uncurry divergenceAt) (B,W) := by
  have hd : (coords B).det ≠ 0 := by rw [coords_det]; exact hb.ne'
  have he : Function.uncurry divergenceAt = fun z : Mat × Mat =>
      (coords z.2 * (coords z.1).adjugate).trace / (coords z.1).det :=
    funext fun z => divergence_formula _ _
  rw [he]
  have h₁ : Continuous (fun z : Mat × Mat => coords z.1) := continuous_coords.comp continuous_fst
  have h₂ : Continuous (fun z : Mat × Mat => coords z.2) := continuous_coords.comp continuous_snd
  have hn := (h₂.matrix_mul h₁.matrix_adjugate).matrix_trace
  exact hn.continuousAt.div h₁.matrix_det.continuousAt hd

variable {K : Field} {φ : Potential} {X : Sheet} {T a m : ℝ}

lemma jacobian_of_divergence (h : Classical K φ X (Ico 0 T)) (hc : ContDiff ℝ ∞ φ)
    (hk : TidalIdentity K) (hm : 0 < m)
    (hb : ∀ t ∈ Ioo 0 T, ∀ q, -m ≤ divergenceAt (A X t q) (DV X t q)) :
    ∀ t ∈ Ico 0 T, ∀ q, exp (-m*T) ≤ J X t q := by
  intro t ht q
  obtain ⟨H,hH⟩ := h.labelFlow hc hk q
  let D := fun u => (aPath X q u).det
  let θ := fun u => (S (aPath X q) (vPath X q) u).trace
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hsub' : Ioo 0 t ⊆ Ioo 0 T := fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hf : ContinuousOn (fun s => -m*s - log (D s)) (Icc 0 t) :=
    (continuousOn_const.mul continuousOn_id).sub
      ((hH.contA.det.mono hsub).log fun u hu => (hH.pos _ (hsub hu)).ne')
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun u => -m*u - log (D u)) (-m - θ s) s := by
    have hne : D s ≠ 0 := (hH.pos _ (hsub (Ioo_subset_Icc_self hs))).ne'
    have hlog : HasDerivAt (fun u => log (D u)) (θ s) s := by
      apply ((hH.deriv_det (hsub' hs)).log hne).congr_deriv
      exact mul_div_cancel_left₀ _ hne
    exact (((hasDerivAt_id' s).const_mul (-m)).sub hlog).congr_deriv (by rw [mul_one])
  have hle := le_of_deriv_nonpos ht.1 hf hd
    (fun s hs => sub_nonpos.mpr (hb s (hsub' hs) q))
  have h0 : D 0 = 1 := by rw [show D 0 = (aPath X q 0).det from rfl,hH.init,Matrix.det_one]
  rw [h0, log_one, mul_zero, sub_zero] at hle
  rw [← aPath_det, ← le_log_iff_exp_le (hH.pos _ ht)]
  exact (mul_le_mul_of_nonpos_left ht.2.le (neg_nonpos.mpr hm.le)).trans (sub_nonpos.mp hle)

lemma compression_point (h : Classical K φ X (Ico 0 T)) (hc : ContDiff ℝ ∞ φ)
    (hk : TidalIdentity K) (hT : 0 < T) (hm : 0 < m)
    (hl : Tendsto (fun t => ⨅ q, J X t q) (𝓝[<] T) (𝓝 0)) :
    ∃ t ∈ Ioo 0 T, ∃ q, divergenceAt (A X t q) (DV X t q) < -m := by
  by_contra! hb
  have hle := jacobian_of_divergence h hc hk hm hb
  have hx : exp (-m*T) ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact le_ciInf (hle t (Ioo_subset_Ico_self ht))
  exact (exp_pos _).not_ge hx

lemma remaining_time (h : Classical K φ X (Ico 0 T)) (hc : ContDiff ℝ ∞ φ)
    (hk : TidalIdentity K) (ha : a ∈ Ico 0 T) (q : E) {r : ℝ} (hr : 0 < r)
    (hdiv : divergenceAt (A X a q) (DV X a q) < -(√3 + 3/r)) :
    T - a < r := by
  obtain ⟨H,hH⟩ := h.labelFlow hc hk q
  have hθ := theta_lower hH.contA.det hH.contS.trace hH.pos
    (fun _ ht => hH.deriv_det ht) (fun _ ht => hH.deriv_theta ht)
    (fun u hu => by
      have hn := one_div_pos.mpr (hH.pos _ (Ioo_subset_Ico_self hu))
      linarith only [hn,trace_sq_le (S (aPath X q) (vPath X q) u)]) ha
  change -3 - √3 * (T-a) ≤ (T-a)*divergenceAt (A X a q) (DV X a q) at hθ
  have he := hθ.trans_lt (mul_lt_mul_of_pos_left hdiv (sub_pos.mpr ha.2))
  have he' : (T-a)*3/r < 3 := by rw [mul_div_assoc]; linarith only [he]
  linarith only [(div_lt_iff₀ hr).mp he']

theorem short_remainder (h : Classical K φ X (Ico 0 T)) (hc : ContDiff ℝ ∞ φ)
    (hk : TidalIdentity K) (hT : 0 < T) {r : ℝ} (hr : 0 < r)
    (hl : Tendsto (fun t => ⨅ q, J X t q) (𝓝[<] T) (𝓝 0)) :
    ∃ a ∈ Ioo 0 T, ∃ e : ℝ, 0 < e ∧
      ∀ {ψ : Potential} {Y : Sheet} {U : ℝ}, Classical K ψ Y (Ico 0 U) →
      ContDiff ℝ ∞ ψ → a < U →
      (∀ q, ‖A Y a q - A X a q‖ ≤ e ∧ ‖DV Y a q - DV X a q‖ ≤ e) → U-a < r := by
  obtain ⟨a,ha,q,hq⟩ := compression_point h hc hk hT
    (show 0 < √3 + 3/r by positivity) hl
  have hx : ContinuousAt (Function.uncurry divergenceAt) (A X a q, DV X a q) :=
    continuous_divergenceAt (h.2 a (Ioo_subset_Ico_self ha) q)
  obtain ⟨e,he,hδ⟩ := Metric.eventually_nhds_iff.mp
    (hx.eventually (gt_mem_nhds hq))
  refine ⟨a,ha,e/2,half_pos he,?_⟩
  intro ψ Y U hY hψ hu hb
  refine remaining_time hY hψ hk ⟨ha.1.le,hu⟩ q hr (hδ (y := (A Y a q,DV Y a q)) ?_)
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact max_lt ((hb q).1.trans_lt (half_lt_self he)) ((hb q).2.trans_lt (half_lt_self he))

end ColdSheet.Three.Density
