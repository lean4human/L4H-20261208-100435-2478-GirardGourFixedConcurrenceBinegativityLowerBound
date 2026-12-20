-- trureturing-ref: 47c93c71386f1c9ca80eb22dd7dc9c7fb3576889
import Target
import ConvexRoof
import BinegativityBounds

open Matrix
open scoped MatrixOrder ComplexOrder
open BinegativityStudy

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro σ hσ
    let n := 2*((girardGourPartialTranspose σ)⁻).trace.re
    let c := girardGourConcurrence σ
    have hn : 0 ≤ n := mul_nonneg (by norm_num)
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg (girardGourPartialTranspose σ))).trace_nonneg).1
    have hn1 : n ≤ 1 := negativity_le_one σ hσ
    have hc : 0 ≤ c := concurrence_nonneg σ
    have hcd : c ≤ concurrenceAtNegativity n :=
      (concurrence_le_negativity_curve σ hσ).trans (min_le_right _ _)
    exact (fixed_concurrence_of_curve c n hc hn hn1 hcd).trans (fixed_negativity_bound σ hσ)
  · exact sigma_attains
