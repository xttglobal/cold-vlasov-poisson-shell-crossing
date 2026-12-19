/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Result
import ColdSheet.Three.Avoid.Result
import ColdSheet.Three.Avoid.Marginal

noncomputable section
open Set MeasureTheory Function
namespace ColdSheet.Three.Weak

theorem euclideanSuperposition : EuclideanSuperposition := by
  intro T hT b ν hm hp hn he hi
  obtain ⟨μ,hμ,ht,hb,heq,htest⟩ := SP.space_time hT hm hp hn he hi
  haveI : IsFiniteMeasure μ := hμ
  have hmass : μ.real univ = T := by
    calc
      μ.real univ = (μ.map Prod.fst).real univ := by
        rw [measureReal_def, measureReal_def, Measure.map_apply measurable_fst MeasurableSet.univ,
          preimage_univ]
      _ = T := by
        rw [ht, measureReal_restrict_apply_univ, Real.volume_real_Icc, sub_zero, max_eq_left hT.le]
  have hd := SP.dual_of_eqn hT ht hm hb heq
  obtain ⟨πp,hπ,hts,hs⟩ := SP.represent hT hmass hm hb hd
  haveI : IsProbabilityMeasure πp := hπ
  refine ⟨πp,hπ,SP.marginal hT hp hn ?_,hs⟩
  intro f hf hsupp
  exact (hts f hf hsupp).trans (htest f (hf.integrable_of_hasCompactSupport hsupp))

end ColdSheet.Three.Weak
