/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Terminal
import ColdSheet.Three.Density.Horizon
import ColdSheet.Three.Density.Lower
import ColdSheet.Three.Before.Results

/-! # From compact dependence to openness at the first crossing -/
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace ColdSheet.Three.Density

lemma periodic_sub {g k : Field} (hg : Periodic3 g) (hk : Periodic3 k) : Periodic3 (g-k) :=
  fun x y he => congrArg₂ (· - ·) (hg x y he) (hk x y he)

lemma seminorm_periodic_le_add {g k : Field} (hg : Periodic3 g) (hk : Periodic3 k)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k) :
    seminorm g ≤ seminorm k + seminorm (g-k) := by
  have hp := periodic_sub hg hk
  obtain ⟨M,hM⟩ := hp.bounded (hcg.continuous.sub hck.continuous)
  obtain ⟨N,hN⟩ := hk.bounded hck.continuous
  have h₁ := summable_smooth hck hk.derivative
  have h₂ := summable_smooth (g := g-k) (hcg.sub hck) hp.derivative
  rw [seminorm, seminorm, seminorm, ← h₁.tsum_add h₂]
  refine (summable_smooth hcg hg.derivative).tsum_le_tsum ?_ (h₁.add h₂)
  intro j
  apply modulus_le _ (scale_pos j)
  intro q v hv
  have he : secondDiff g q v = secondDiff k q v + secondDiff (g-k) q v := by
    simp only [secondDiff, Pi.sub_apply, two_smul]
    abel
  rw [he, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (diff_le_modulus hN (scale_pos j) q v hv)
    (diff_le_modulus hM (scale_pos j) q v hv))

variable {K : Field} {Γ φ ψ : Potential} {X Y : Sheet} {τ T t η C e D : ℝ}

lemma transfer_norms (hX : Classical K φ X (Ico 0 τ)) (hY : Classical K ψ Y (Ico 0 T))
    (hx : t ∈ Ico 0 τ) (hy : t ∈ Ico 0 T)
    (hD : seminorm (X.x t) ≤ D ∧ seminorm (X.v t) ≤ D)
    (he : seminorm (Y.x t - X.x t) ≤ e ∧ seminorm (Y.v t - X.v t) ≤ e) :
    (∀ q, ‖A Y t q - A X t q‖ ≤ 3*e ∧ ‖DV Y t q - DV X t q‖ ≤ 3*e) ∧
    seminorm (Y.x t) ≤ D+e ∧ seminorm (Y.v t) ≤ D+e := by
  obtain ⟨hl,hp,_⟩ := hX.1.2.1 t hx
  obtain ⟨hl',hp',_⟩ := hY.1.2.1 t hy
  have hx' := slice_smooth hX.1.2.2.1 hx
  have hy' := slice_smooth hY.1.2.2.1 hy
  have hv := slice_smooth hX.1.2.2.2.1 hx
  have hv' := slice_smooth hY.1.2.2.2.1 hy
  exact ⟨fun q =>
    ⟨(derivative_displacement (displacement_periodic hl' hl) hy' hx' q).trans
      (mul_le_mul_of_nonneg_left he.1 (by norm_num)),
      (derivative_displacement (periodic_sub hp' hp) hv' hv q).trans
        (mul_le_mul_of_nonneg_left he.2 (by norm_num))⟩,
    (seminorm_le_add hl' hl hy' hx').trans (add_le_add hD.1 he.1),
    (seminorm_periodic_le_add hp' hp hv' hv).trans (add_le_add hD.2 he.2)⟩

theorem open_at (hg : IsGreen Γ K) (hφ : InG K φ) (hX : Classical K φ X (Ico 0 τ))
    (hi : Inputs X τ) (hτ : 0 < τ) (hl : Tendsto (fun t => ⨅ q, J X t q) (𝓝[<] τ) (𝓝 0))
    (hη : 0 < η) (hC : 0 < C) (hest : BesovEstimate K X τ η C)
    -- Hypothesis: the compact interval estimate of Section 12.3.
    (hdep : ∀ a ∈ Ioo 0 τ, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧
      ∀ ψ, Datum ψ → bNorm (ψ - φ) < r → ∀ (Y : Sheet) (T : ℝ),
        Classical K ψ Y (Ico 0 T) → ∀ s ∈ Ico 0 T, s ≤ a →
          seminorm (Y.x s - X.x s) ≤ δ ∧ seminorm (Y.v s - X.v s) ≤ δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ψ, SmoothMeanZero ψ → bNorm (ψ - φ) < r → InG K ψ := by
  obtain ⟨D,hD,hbound⟩ := reference_seminorm hX hi
  obtain ⟨b,hb,hrank⟩ := reference_margin hφ hX hi
  let c := b/2
  have hc : 0 < c := half_pos hb
  let e := min η c / 6
  have he : 0 < e := div_pos (lt_min hη hc) (by norm_num)
  have he' : 6*e ≤ η ∧ 6*e ≤ c := by
    rw [show 6*e = min η c by unfold e; ring]
    exact ⟨min_le_left _ _,min_le_right _ _⟩
  have hD' : 0 < D+e := add_pos hD he
  obtain ⟨κ,hκ,hdet⟩ := prefix_det (tidalIdentity hg) (add_pos hτ zero_lt_one) hD'.le hc
  let L := D+e + C / κ * (2 + (D+e+e))^2
  have hL : 0 < L := add_pos_of_pos_of_nonneg hD'
    (mul_nonneg (div_nonneg hC.le hκ.le) (sq_nonneg _))
  obtain ⟨a,ha,d,hd,hrem⟩ := short_remainder hX hφ.1.1.2.1 (tidalIdentity hg) hτ
    (lt_min zero_lt_one (div_pos he hL)) hl
  obtain ⟨r,hr,hclose⟩ := hdep a ha (min e (d/3)) (lt_min he (by positivity))
  obtain ⟨r₀,hr₀,hdat⟩ := datum_open hφ.1
  refine ⟨min r₀ r,lt_min hr₀ hr,?_⟩
  intro ψ hψ hnorm
  have hdψ := hdat ψ hψ (lt_min_iff.mp hnorm).1
  refine ⟨hdψ,c,1,hc,zero_lt_one,?_⟩
  intro T Y hY t ht q _
  have hclose' := hclose ψ hdψ (lt_min_iff.mp hnorm).2 Y T hY
  have hh (s : ℝ) (hs : s ∈ Ico 0 T) (hsa : s ≤ a) :=
    transfer_norms hX hY ⟨hs.1,hsa.trans_lt ha.2⟩ hs
      (hbound s ⟨hs.1,hsa.trans_lt ha.2⟩) (hclose' s hs hsa)
  have hsmall : 3 * min e (d/3) ≤ 3*e := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hpre (s : ℝ) (hs : s ∈ Ico 0 T) (hsa : s ≤ a) (p : E) : c ≤ σ₂ (A Y s p) := by
    have hw := sigma_sub_norm (A Y s p) (A X s p)
    rw [norm_sub_rev] at hw
    have hx : 2*c ≤ σ₂ (A X s p) := by
      rw [show 2*c = b by unfold c; ring]
      exact hrank s ⟨hs.1,hsa.trans_lt ha.2⟩ p
    linarith only [hw,hx,he,he'.2,hsmall,((hh s hs hsa).1 p).1]
  rcases le_or_gt t a with hta | hta
  · exact hpre t ht hta q
  have haT := hta.trans ht.2
  obtain ⟨hnear,hx,hv⟩ := hh a ⟨ha.1.le,haT⟩ le_rfl
  have hsd : 3 * min e (d/3) ≤ d := by linarith only [min_le_right e (d/3)]
  have hu := lt_min_iff.mp (hrem hY hψ.2.1 haT (fun p =>
    ⟨(hnear p).1.trans hsd,(hnear p).2.trans hsd⟩))
  have hD₀ := (hh 0 ⟨le_rfl,ha.1.trans haT⟩ ha.1.le).2.2
  have hDe := add_le_add (le_refl D) (min_le_left e (d/3))
  refine terminal_rank hg hY hest hC.le hκ ha haT he he'.1
    (hx.trans hDe) (hv.trans hDe) ((lt_div_iff₀ hL).mp hu.2) (fun p => (hnear p).1.trans hsmall)
    ?_ (fun s hs => hpre s ⟨hs.1,hs.2.trans haT⟩ hs.2.le) ?_ t ⟨hta.le,ht.2⟩ q
  · intro p
    apply le_trans _ (hrank a (Ioo_subset_Ico_self ha) p)
    exact (add_le_add le_rfl he'.2).trans_eq (by unfold c; ring)
  · intro u hu' hσ
    exact hdet hY hψ.2.1 hu'.2.le (by linarith only [hu'.2,hu.1,ha.2]) (hD₀.trans hDe) hσ

end ColdSheet.Three.Density
