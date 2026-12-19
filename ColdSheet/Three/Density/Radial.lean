/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.KernelShift
import ColdSheet.Three.Density.Dyadic

/-! # Radial bounds for the kernel and its second difference -/
noncomputable section
open MeasureTheory Filter Set Real ColdSheet.Three.Geometry
open scoped Topology
namespace ColdSheet.Three.Density

def disk (q : E) (r : ℝ) := {p | td q p ≤ r}

lemma disk_meas (q : E) (r : ℝ) : MeasurableSet (disk q r) :=
  measurableSet_le (continuous_td.comp (continuous_const.prodMk continuous_id)).measurable
    measurable_const

lemma disk_bound {r : ℝ} (q : E) (hr : 0 < r) : dq.real (disk q r) ≤ (2*r)^3 := by
  refine (measureReal_mono ?_).trans (box_bound q hr)
  intro p hp i _
  apply Metric.mem_closedBall.mpr
  exact (circle_le_td p q i).trans ((td_comm p q).le.trans hp)

lemma region_bound {r C : ℝ} {q : E} {S : Set E} {g : Potential}
    (hi : Integrable g dq) (hr : 0 < r) (hC : 0 ≤ C) (hS : MeasurableSet S)
    (hsub : S ⊆ disk q r) (hb : ∀ p ∈ S, g p ≤ C) :
    (∫ p in S, g p ∂dq) ≤ (2*r)^3*C := by
  refine (setIntegral_mono_on hi.integrableOn (integrableOn_const (by finiteness)) hS hb).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((measureReal_mono hsub).trans (disk_bound q hr)) hC

theorem near_integral {q : E} {g : Potential} {B r : ℝ} (hi : Integrable g dq)
    (hB : 0 ≤ B) (hr : 0 < r) (hz : ∀ p, td q p = 0 → g p = 0)
    (hb : ∀ p, 0 < td q p → g p ≤ B / td q p ^ 2) :
    (∫ p in disk q r, g p ∂dq) ≤ 64*B*r := by
  let R := fun n => r * scale n
  let A := fun n => ∫ p in disk q (R n), g p ∂dq
  have hp (n) : 0 < R n := mul_pos hr (scale_pos _)
  have hs (n) : R (n+1) = R n / 2 := by unfold R; rw [scale_succ,mul_div_assoc]
  have hsub (n) : disk q (R (n+1)) ⊆ disk q (R n) :=
    fun _ h => le_trans h ((hs n).le.trans (half_le_self (hp n).le))
  have hl : Tendsto R atTop (𝓝 0) := by
    simpa only [mul_zero] using Sheet.dyadic_zero.const_mul r
  have ht : Tendsto A atTop (𝓝 0) := by
    have hh := tendsto_setIntegral_of_antitone (fun n => disk_meas q (R n))
      (antitone_nat_of_succ_le hsub) ⟨0,hi.integrableOn⟩
    have he : (∫ p in ⋂ j, disk q (R j), g p ∂dq) = 0 := by
      refine (setIntegral_congr_fun (MeasurableSet.iInter fun _ => disk_meas _ _)
        (g := fun _ => (0:ℝ)) ?_).trans (by simp)
      intro p h
      exact hz p (le_antisymm (ge_of_tendsto hl (Eventually.of_forall fun j =>
        mem_iInter.mp h j)) (td_nonneg _ _))
    rwa [he] at hh
  have hdiff (n) : A n - A (n+1) ≤ 32*B*R n := by
    unfold A
    rw [← setIntegral_sdiff (disk_meas _ _) hi.integrableOn (hsub n)]
    refine (region_bound hi (hp n) (div_nonneg hB (sq_nonneg (R (n+1))))
      ((disk_meas _ _).diff (disk_meas _ _)) sdiff_subset ?_).trans_eq ?_
    · intro p h
      have hd : R (n+1) < td q p := not_le.mp h.2
      exact (hb _ ((hp _).trans hd)).trans (div_le_div_of_nonneg_left hB
        (sq_pos_of_pos (hp _)) (pow_le_pow_left₀ (hp _).le hd.le _))
    · rw [hs]
      have h := hp n
      field_simp
      ring
  have he (n) : A 0 ≤ A n + 64*B*(r-R n) := by
    induction n with
    | zero => simp [R,scale]
    | succ n ih => rw [hs]; linarith only [hdiff n,ih]
  have hlim := ht.add ((tendsto_const_nhds (x := 64*B)).mul
    ((tendsto_const_nhds (x := r)).sub hl))
  have hfinal := ge_of_tendsto hlim (Eventually.of_forall he)
  simpa only [A,R,scale,pow_zero,mul_one,zero_add,sub_zero] using hfinal

theorem far_integral {q : E} {g : Potential} {B r α : ℝ} (hi : Integrable g dq)
    (hB : 0 ≤ B) (hr : 0 < r) (hα : α < 1)
    (hb : ∀ p, r < td q p → g p ≤ B * td q p ^ (α-4)) :
    (∫ p in (disk q r)ᶜ, g p ∂dq) ≤ 64*B/(1-2^(α-1)) * r^(α-1) := by
  let A := fun s => ∫ p in (disk q s)ᶜ, g p ∂dq
  let K := 64*B/(1-2^(α-1))
  have h₂ : 0 < 1 - (2:ℝ)^(α-1) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hk : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) hB) h₂.le
  have hf (s : ℝ) (hr' : r ≤ s) : A s - A (2*s) ≤ 64*B*s^(α-1) := by
    have hs := hr.trans_le hr'
    have hsub : disk q s ⊆ disk q (2*s) := fun p h => (show td q p ≤ s from h).trans (by linarith)
    unfold A
    rw [← setIntegral_sdiff (disk_meas _ _).compl hi.integrableOn (compl_subset_compl.mpr hsub)]
    refine (region_bound hi (mul_pos zero_lt_two hs)
      (mul_nonneg hB (rpow_nonneg hs.le (α-4))) ((disk_meas _ _).compl.diff (disk_meas _ _).compl)
      (fun p h => not_not.mp h.2) ?_).trans_eq ?_
    · intro p h
      have hp : s < td q p := not_le.mp h.1
      exact (hb p (hr'.trans_lt hp)).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hs hp.le (by linarith)) hB)
    · rw [show α-1 = (α-4)+(3:ℕ) by norm_num; ring, rpow_add hs,rpow_natCast]
      ring
  have hstep (n : ℕ) (s : ℝ) (hs : r ≤ s) (h : 1 ≤ (2:ℝ)^n*s) : A s ≤ K*s^(α-1) := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,one_mul] at h
      have he : disk q s = univ := eq_univ_of_forall fun p => (td_le_one q p).trans h
      simp only [A,he,compl_univ,setIntegral_empty]
      exact mul_nonneg hk (rpow_nonneg (hr.le.trans hs) _)
    | succ n ih =>
      have hs' := hr.trans_le hs
      rw [pow_succ,mul_assoc] at h
      have h₁ := ih (2*s) (by linarith) h
      rw [mul_rpow zero_le_two hs'.le] at h₁
      have he : K * (1-2^(α-1)) = 64*B := div_mul_cancel₀ _ h₂.ne'
      linarith only [hf s hs,h₁,congrArg (· * s^(α-1)) he]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/r) one_lt_two
  exact hstep n r le_rfl ((div_lt_iff₀ hr).mp hn).le

end ColdSheet.Three.Density
