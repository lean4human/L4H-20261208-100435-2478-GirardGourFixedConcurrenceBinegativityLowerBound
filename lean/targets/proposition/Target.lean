import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order

open Matrix
open scoped MatrixOrder ComplexOrder

abbrev GirardGourTwoQubitMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def girardGourIsDensity (σ : GirardGourTwoQubitMatrix) : Prop :=
  σ.PosSemidef ∧ σ.trace = 1

/-- Partial transpose on the second qubit. -/
def girardGourPartialTranspose (σ : GirardGourTwoQubitMatrix) : GirardGourTwoQubitMatrix :=
  fun (i, j) (k, l) => σ (i, l) (k, j)

/-- The binegativity in Eq. (1). The spectral negative part is positive semidefinite. -/
noncomputable def girardGourBinegativity (σ : GirardGourTwoQubitMatrix) : ℝ :=
  ((girardGourPartialTranspose σ)⁻).trace.re +
    2 * ((girardGourPartialTranspose ((girardGourPartialTranspose σ)⁻))⁻).trace.re

noncomputable def girardGourPureConcurrence (ψ : Fin 2 × Fin 2 → ℂ) : ℝ :=
  2 * ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖

/-- The convex roof over finite decompositions into unit vectors. For a density matrix
the trace condition ensures that the nonnegative weights sum to one. -/
noncomputable def girardGourConcurrence (σ : GirardGourTwoQubitMatrix) : ℝ :=
  sInf {s | ∃ (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → Fin 2 × Fin 2 → ℂ),
    (∀ i, 0 ≤ p i) ∧ (∀ i, ∑ x, ‖ψ i x‖ ^ 2 = 1) ∧
      σ = ∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i)) ∧
      s = ∑ i, p i * girardGourPureConcurrence (ψ i)}

/-- The boundary value of negativity in Eq. (5), indexed by concurrence. -/
noncomputable def girardGourNuAtConcurrence (c : ℝ) : ℝ :=
  Real.sqrt ((1 - c) ^ 2 + c ^ 2) - (1 - c)

/-- The binegativity boundary in Eq. (7), indexed by concurrence. -/
noncomputable def girardGourFixedConcurrenceBound (c : ℝ) : ℝ :=
  girardGourNuAtConcurrence c / 2 * (1 + c / Real.sqrt ((1 - c) ^ 2 + c ^ 2))

/-- The family in Eq. (6), mixing the Bell state with the basis state at `(1, 0)`. -/
noncomputable def girardGourSigma (c : ℝ) : GirardGourTwoQubitMatrix :=
  let bell : Fin 2 × Fin 2 → ℂ := fun (i, j) =>
    if i = j then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
  let ket10 : Fin 2 × Fin 2 → ℂ := fun x => if x = (1, 0) then 1 else 0
  (c : ℂ) • vecMulVec bell (star bell) +
    ((1 - c : ℝ) : ℂ) • vecMulVec ket10 (star ket10)

/-- The conjecture after Eq. (7) and its attainment by Eq. (6) on the full interval. -/
def wishpool_target_prop : Prop :=
  (∀ σ : GirardGourTwoQubitMatrix, girardGourIsDensity σ →
    girardGourFixedConcurrenceBound (girardGourConcurrence σ) ≤ girardGourBinegativity σ) ∧
  (∀ c : ℝ, 0 ≤ c → c ≤ 1 →
    girardGourIsDensity (girardGourSigma c) ∧
    girardGourConcurrence (girardGourSigma c) = c ∧
    girardGourBinegativity (girardGourSigma c) = girardGourFixedConcurrenceBound c)
