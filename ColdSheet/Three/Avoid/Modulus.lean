/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Avoid.Event
import ColdSheet.Three.Avoid.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The velocity residual controls both compactness and the final integral equation. -/
noncomputable section
open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal
namespace ColdSheet.Three.Weak.SP

variable {T s t : ℝ} {hT : 0 < T} {μ : Measure Z} [IsFiniteMeasure μ] {b : Z → Ambient}
  {π : Measure (Trial T)} [IsProbabilityMeasure π] {γ : ATPath T} {u : ℝ → Ambient}

lemma Driven.steps (h : Driven hT γ u) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    read hT γ t = read hT γ s + ∫ a in Icc s t, u a := by
  have hi := intervalIntegral.integral_interval_sub_left
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (h.1.mono_set (Icc_subset_Icc le_rfl ht.2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (h.1.mono_set (Icc_subset_Icc le_rfl hs.2)))
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le hs.1,
    intervalIntegral.integral_of_le hst] at hi
  rw [h.2 t ht,h.2 s hs,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← hi]
  abel

lemma Driven.increment (h : Driven hT γ u)
    {c : Z → Ambient} (hc : Continuous c) {M : ℝ} (hM : ∀ z, ‖c z‖ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (read hT γ s) (read hT γ t) ≤ M * dist s t + Action hT (fun z v => ‖v-c z‖) γ u := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this ht hs (le_of_not_ge hst)
  let C := fun a => c (a,read hT γ a)
  have hC : Continuous C := hc.comp (continuous_id.prodMk (continuous_read _ _))
  have hu := h.1.mono_set (Icc_subset_Icc hs.1 ht.2)
  have he := (show IntegrableOn (fun a => ‖u a-C a‖) (Icc 0 T) volume from
    (h.1.sub hC.integrableOn_Icc).norm)
  rw [dist_comm,dist_eq_norm,h.steps hs ht hst,add_sub_cancel_left,
    Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h₁ : (∫ a in Icc s t, ‖u a‖) ≤ ∫ a in Icc s t, M + ‖u a-C a‖ := by
    apply integral_mono hu.norm ((integrable_const M).add (he.mono_set (Icc_subset_Icc hs.1 ht.2)))
    exact fun a => (norm_le_norm_add_norm_sub (C a) (u a)).trans
      (add_le_add (hM _) (norm_sub_rev _ _).le)
  rw [integral_add (integrable_const M) (he.mono_set (Icc_subset_Icc hs.1 ht.2)),
    setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hst,mul_comm] at h₁
  exact h₁.trans (add_le_add le_rfl (setIntegral_mono_set he
    (Eventually.of_forall fun _ => norm_nonneg _) (Icc_subset_Icc hs.1 ht.2).eventuallyLE))

lemma read_val (hT : 0 < T) (γ : ATPath T) (s : Icc (0:ℝ) T) : read hT γ s = γ s := by
  unfold read
  exact congrArg γ (Subtype.ext (clamp_eq s.property))

theorem LawBound.ae_modulus (h : LawBound hT μ b π) (hb : Integrable b μ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ U : Trial T ∂π, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ γ in (U : Filter (ATPath T)),
      ∀ s t : Icc (0:ℝ) T, dist (γ s) (γ t) ≤ M * dist s t + a := by
  apply h.ae_property _ ha
  intro ε hε
  obtain ⟨c,hc,hs,he⟩ := approx hb ε hε
  obtain ⟨M,hM,hbound⟩ := bounded_compact hc hs
  let A := {γ : ATPath T | ∀ s t : Icc (0:ℝ) T, dist (γ s) (γ t) ≤ M*dist s t + a}
  refine ⟨_,0,A,Nice.error c hc hs,by simpa using he,?_,fun _ hA => ⟨M,hM,hA⟩⟩
  intro γ u hγ
  rw [add_zero]
  refine ⟨integral_nonneg (fun _ => norm_nonneg _), fun hn => le_of_not_gt fun hlt => hn ?_⟩
  intro s t
  have hh := hγ.increment hc hbound s.property t.property
  rw [read_val,read_val] at hh
  exact hh.trans (add_le_add le_rfl hlt.le)

theorem LawBound.cauchy (h : LawBound hT μ b π) (hμ : μ.real univ = T) (hb : Integrable b μ) :
    ∀ᵐ U : Trial T ∂π, Cauchy (U : Filter (ATPath T)) := by
  have hall : ∀ᵐ U : Trial T ∂π, ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ γ in (U : Filter (ATPath T)),
      ∀ s t : Icc (0:ℝ) T, dist (γ s) (γ t) ≤ M*dist s t + 1/(n+1:ℝ) :=
    ae_all_iff.mpr fun n => h.ae_modulus hb (by positivity)
  filter_upwards [hall,h.ae_visit hμ] with U hu hv
  apply trial_cauchy
  · obtain ⟨M,hM,hc⟩ := hu 0
    obtain ⟨N,hn⟩ := hv
    refine ⟨closedBall 0 (M*T+1+N),isCompact_closedBall _ _,?_⟩
    filter_upwards [hc,hn] with γ hg hv' t
    obtain ⟨s,hs,hx⟩ := hv'
    let a : Icc (0:ℝ) T := ⟨s,hs⟩
    have hxa : ‖γ a‖ ≤ N := (read_val hT γ a) ▸ hx
    have hst : dist t a ≤ T := by
      change dist (t.val) s ≤ T
      rw [Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hs.1).trans t.property.2,
        (sub_le_self _ t.property.1).trans hs.2⟩
    rw [mem_closedBall,dist_zero_right]
    have h' := hg t a
    norm_num at h'
    rw [← dist_zero_right]
    rw [← dist_zero_right] at hxa
    exact (dist_triangle _ (γ a) _).trans
      (add_le_add (h'.trans (add_le_add (mul_le_mul_of_nonneg_left hst hM) le_rfl)) hxa)
  · intro ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨M,hM,hm⟩ := hu n
    refine ⟨ε/2/(M+1),by positivity,?_⟩
    filter_upwards [hm] with γ hg s t hst
    have hd := (lt_div_iff₀ (by positivity : 0 < M+1)).mp hst
    refine (hg s t).trans_lt ?_
    linarith only [hd,hn,dist_nonneg (x := s) (y := t)]

end ColdSheet.Three.Weak.SP
