/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Trajectory
import ColdSheet.Three.Sheet.Rates

/-! # Cubic lattice rate in Theorem A(iv)
A transport plan pairs the entire cell with its corner particle. The
finitely many coarse meshes are covered separately by a velocity bound. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

variable {n : ℕ} {K : Field} {χ φ : Potential} {Y X : Sheet}
    {P : Particles n} {ε C c₀ θ T t : ℝ}

private lemma all_meshes {p : ℕ → ℝ → Prop}
    (hmono : ∀ n a b, a ≤ b → p n a → p n b)
    (hfinite : ∀ n, 0 < n → ∃ A, p n A)
    (he : ∀ᶠ n in atTop, p n C) :
    ∃ A, 0 < A ∧ ∀ n, 0 < n → p n A := by
  have hf (n : ℕ) : ∃ A, 0 < n → p n A := by
    by_cases hn : 0 < n
    · obtain ⟨A,hA⟩ := hfinite n hn
      exact ⟨A,fun _ => hA⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose A hA using hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨B,hB⟩ := ((Set.finite_Iio N).image A).bddAbove
  refine ⟨max 1 (max B C),lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun n hn => ?_⟩
  rcases lt_or_ge n N with h | h
  · exact hmono n (A n) _ ((hB ⟨n,h,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (hA n hn)
  · exact hmono n C _ ((le_max_right _ _).trans (le_max_right _ _)) (hN n h)

private lemma fixed_mesh (hs : SoftBounds K χ) (hT : 0 ≤ T)
    (hX : RegularSheet K φ X T) (hn : 0 < n) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ D : ℝ, ∀ P : Particles n, Lattice K χ ε φ P T → ∀ t ∈ Icc 0 T,
      W₁ (empirical P t) (law X t) ≤ ENNReal.ofReal D := by
  obtain ⟨M,hM,hb⟩ := soft_bdd hs he
  obtain ⟨B,hB⟩ := velocity_bounded hX.2.1
  refine ⟨1 + ((M*T + B) + B),fun P hP t ht => transport_bound hn hX.2.1 ht ?_⟩
  intro q _
  apply add_le_add (td_le_one _ _)
  let i := cell hn q
  have h : ‖P.v t i - P.v 0 i‖ ≤ M*T := by
    have hd (s : ℝ) (hs : s ∈ Icc 0 T) := ((hP i).2.2 s hs).2
    have hc := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun s _ => norm_accel_le hn hb (P.x s) i) (left_mem_Icc.mpr hT) ht
    rw [sub_zero,Real.norm_of_nonneg ht.1] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left ht.2 hM)
  have h₀ : ‖P.v 0 i‖ ≤ B := by
    rw [(hP i).2.1,← hX.1.2]
    exact hB 0 (left_mem_Icc.mpr hT) _
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_le_norm_sub_add _ (P.v 0 i)).trans (add_le_add h h₀)) (hB _ ht _))

private lemma transport_rate (hn : 0 < n) (hc : 0 < c₀) (hθ : 0 < θ) (hC : 0 ≤ C)
    (hX : Regularity X (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hP : ∀ q ∈ unitCell, ‖P.x t (cell hn q) - Y.x t q‖ +
      ‖P.v t (cell hn q) - Y.v t q‖ ≤ rate c₀ n / 4)
    (hY : ∀ q, ‖Y.x t q - X.x t q‖ ≤ C * rate c₀ n ^ θ ∧
      ‖Y.v t q - X.v t q‖ ≤ C * rate c₀ n ^ (θ/2)) :
    W₁ (empirical P t) (law X t) ≤ ENNReal.ofReal
      ((1+2*C) * rate (min c₀ (c₀*(θ/2))) n) := by
  apply transport_bound hn hX ht
  intro q hq
  have hx := (td_le_norm_sub (P.x t (cell hn q)) (X.x t q)).trans
    (norm_sub_le_norm_sub_add_norm_sub _ (Y.x t q) _)
  have hv := norm_sub_le_norm_sub_add_norm_sub (P.v t (cell hn q)) (Y.v t q) (X.v t q)
  exact (add_le_add hx hv).trans (by
    rw [add_add_add_comm]
    exact (add_le_add (hP q hq) (add_le_add (hY q).1 (hY q).2)).trans (rate_cost hc hθ hC n))

/-- The application supplies the hypothesis from the continuum estimate and the integrated
inverse-cube estimate (log2) for the softened sheet. All lattice conclusions
then hold for arbitrary positive n, uniformly over particle solutions. -/
theorem lattice_of_log2 (hs : SoftBounds K χ) (hT : 0 ≤ T) (hX : RegularSheet K φ X T)
    (hθ : 0 < θ) (hC : 0 < C) (hsoft : SoftRate K χ φ X T θ C)
    (hlog : ∃ B : ℝ, 0 < B ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T → ∀ q,
      (∫ s in Icc 0 T, ∫ p, ((ε + td (Y.x s q) (Y.x s p))^3)⁻¹ ∂dq)
        ≤ B * (1-Real.log ε)^2) :
    ∃ c₀ c C' : ℝ, 0 < c₀ ∧ 0 < c ∧ 0 < C' ∧ LatticeRate K χ φ X T c₀ c C' := by
  obtain ⟨B,hB,hlog⟩ := hlog
  obtain ⟨A,hA,hinit⟩ := initial_errors (χ := χ) hT hX
  obtain ⟨M,hM,hb⟩ := hs.2 1
  obtain ⟨c₀,hc,hsmall⟩ := choose_softening hA (by positivity : 0 ≤ 16*M*B) hT
  let c := min c₀ (c₀*(θ/2))
  have hcp : 0 < c := lt_min hc (by positivity)
  let p := fun (n : ℕ) (D : ℝ) => ∀ P : Particles n, Lattice K χ (rate c₀ n) φ P T →
      ∀ t ∈ Icc 0 T, W₁ (empirical P t) (law X t) ≤ ENNReal.ofReal (D * rate c n)
  have hlarge : ∀ᶠ n in atTop, p n (1+2*C) := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hsmall,
      (rate_tendsto hc).eventually (hsoft.and hlog)] with n hn hn' hε
    obtain ⟨⟨⟨Y,hY⟩,hbound⟩,hlog'⟩ := hε
    intro P hP t ht
    have hb' (w : E) : ‖fderiv ℝ (softened K χ (rate c₀ n)) w‖ ≤
        M / (rate c₀ n + td w 0)^3 := by
      simpa only [norm_iteratedFDeriv_one] using hb _ (rate_mem hc n) w
    rw [mul_assoc (16*M)] at hn'
    have htraj := trajectory_bound hn (rate_pos c₀ n) hM.le
      ((hs.1 _ (rate_pos c₀ n)).differentiable (by simp)) hb' hP hY
      (by positivity : 0 < A / n) (by positivity : 0 ≤ B * (1-Real.log (rate c₀ n))^2)
      (hinit n hn _ P Y hP hY) hn' (hlog' Y hY)
    exact transport_rate hn hc hθ hC.le hX.2.1 ht (htraj t ht) (hbound Y hY t ht)
  have hfixed (n : ℕ) (hn : 0 < n) : ∃ D, p n D := by
    obtain ⟨D,hD⟩ := fixed_mesh hs hT hX hn (rate_mem hc n)
    refine ⟨D / rate c n, fun P hP t ht => ?_⟩
    rw [div_mul_cancel₀ D (rate_pos c n).ne']
    exact hD P hP t ht
  obtain ⟨D,hD,hest⟩ := all_meshes (p := p) (fun n a b hab ha P hP t ht =>
    (ha P hP t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hab (rate_pos c n).le))) hfixed hlarge
  exact ⟨c₀,c,D,hc,hcp,hD,fun n hn =>
    ⟨lattice_exists hs (rate_mem hc n) φ hn hT,hest n hn⟩⟩

end ColdSheet.Three.Sheet
