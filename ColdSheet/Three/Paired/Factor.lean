/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Cost
import ColdSheet.Three.Paired.Ratio

/-! # Comparison of the pulled-back coefficients -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry.Paired

variable {J N L M G V H Q r r' d s a t : ℝ} {w : Window}

def factorSize (J N L M G V : ℝ) :=
  max (L*N) (max (J*(L*N)) ((L*(N*G) + J*(G+V)*(L*N)) + J*(L*M*N)))

lemma factor_bounds (hJ : 0 < J) (hN : 0 < N) (hL : 0 < L) (hM : 0 < M)
    (hG : 0 < G) (hV : 0 < V)
    {A A' : Mat} {b b' j : ℝ} (hQ : 0 ≤ Q)
    (ha : ‖A‖ ≤ N) (ha' : ‖A'‖ ≤ N) (hb : |b| ≤ L) (hb' : |b'| ≤ L)
    (hd : ‖A-A'‖ ≤ N*(G*Q)) (he : |b-b'| ≤ L*M*Q)
    (hj : |j| ≤ J) (hc : b ≠ 0 → |1-j| ≤ J*((G+V)*Q)) :
    let C := factorSize J N L M G V
    ‖b • A‖ ≤ C ∧ ‖j • (b' • A')‖ ≤ C ∧ ‖b • A-j • (b' • A')‖ ≤ C*Q := by
  have h₁ : ‖b • A‖ ≤ L*N := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul hb ha (norm_nonneg _) hL.le
  have h₂ : ‖j • (b' • A')‖ ≤ J*(L*N) := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul hj (mul_le_mul hb' ha' (norm_nonneg _) hL.le) (by positivity) hJ.le
  refine ⟨h₁.trans (le_max_left _ _),h₂.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  have e : b • A-j • (b' • A') =
      b • (A-A') + (1-j) • (b • A') + j • ((b-b') • A') := by
    ext1 x
    simp only [sub_apply, add_apply,
      smul_apply, smul_sub, sub_smul, one_smul]
    abel
  have h₃ : ‖b • (A-A')‖ ≤ L*(N*G)*Q := by
    rw [norm_smul,Real.norm_eq_abs,mul_assoc L,mul_assoc N]
    exact mul_le_mul hb hd (norm_nonneg _) hL.le
  have h₄ : ‖(1-j) • (b • A')‖ ≤ J*(G+V)*(L*N)*Q := by
    by_cases hz : b = 0
    · rw [norm_smul,norm_smul,hz,norm_zero,zero_mul,mul_zero]; positivity
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul (hc hz) (mul_le_mul hb ha' (norm_nonneg _) hL.le)
      (by positivity) (by positivity)).trans_eq (by ring)
  have h₅ : ‖j • ((b-b') • A')‖ ≤ J*(L*M*N)*Q := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul hj (mul_le_mul he ha' (norm_nonneg _) (by positivity))
      (by positivity) hJ.le).trans_eq (by ring)
  rw [e]
  refine ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₃ h₄)) h₅)).trans ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hQ

lemma factor_comparison (i : Fin 3) {c : ℝ} (hc : 0 < c)
    (hN : 0 < N) (hL : 0 < L) (hM : 0 < M) (hH : 0 < H) (hV : 0 < V) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X Y : Sheet} {w : Window} {p q u v : E} {s a t d b b' : ℝ},
      MapClass X Y w t → Regular Y w t N → w.BStar ≤ H →
      s ∈ w.interval t → a ∈ w.interval t →
      0 < d → d ≤ td u p → td p q ≤ d → td u v ≤ M*d →
      |s-a| ≤ M*d/td u p → td u p/2 ≤ td v q → td v q ≤ 2*td u p →
      Good i c (A Y a v) (velocity Y a v q) →
      |b| ≤ L → |b'| ≤ L → |b-b'| ≤ L*td u v/td u p →
      (b ≠ 0 → ‖(Y.v s p-Y.v s u)-(Y.v a p-Y.v a u)‖ ≤
        V*td u p*(d/td u p)^(1/3:ℝ)*(1-Real.log d)) →
      let j := det (derivative i Y p (s,u))/det (derivative i Y q (a,v))
      let A₁ := b • contact (A Y s u)
      let A₂ := j • (b' • contact (A Y a v))
      ‖A₁‖ ≤ C ∧ ‖A₂‖ ≤ C ∧ ‖A₁-A₂‖ ≤ C*cost w s a d (td u p) := by
  obtain ⟨J,hJ,hj⟩ := ratio_lip i hc hN
  let G := N*M + H*(M+1)
  let T := V+N*(M+1)
  have hG : 0 < G := by unfold G; positivity
  have hT : 0 < T := by unfold T; positivity
  refine ⟨factorSize J N L M G T,by unfold factorSize; positivity,?_⟩
  intro X Y w p q u v s a t d b b' hy hR hB hs ha hd hdr hp hu ht he he' hg hb hb' hw hv
  have hr := hd.trans_le hdr
  have h₁ := (hR s hs).1 u
  have h₂ := (hR a ha).1 v
  have hj' := hj hr he he' h₁.2.1 h₂.2.1 ((hR _ hs).2.2.1 u p) ((hR _ ha).2.2.1 v q) hg
  have hA := grad_change hy hR hN hH hB hs ha hd hdr (td_le_one _ _) hM hu ht
  have h₃ := (cost_bound w s a hd hdr (td_le_one _ _)).1
  refine factor_bounds hJ hN hL hM hG hT ((div_pos hd hr).le.trans h₃)
    h₁.2.2 h₂.2.2 hb hb' (((hR s hs).2.2.2 _ ha u v).2.trans
      (mul_le_mul_of_nonneg_left hA hN.le)) (hw.trans ?_) hj'.1 ?_
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hL.le) hr.le).trans ?_
    rw [← mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  intro hne
  refine hj'.2.trans (mul_le_mul_of_nonneg_left ?_ hJ.le)
  rw [add_mul G]
  exact add_le_add hA (vel_change hR hN hM hV ha hd hdr (td_le_one _ _) hu hp (hv hne))

end ColdSheet.Three.Geometry.Paired
