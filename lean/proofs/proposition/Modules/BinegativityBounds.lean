import Target
import Mathlib
import D5.S3.Quantum.Foundation.FiniteTraceDistance
import MatrixBounds
import ConvexRoof

/- Adapted from The Omega Institute, TrureTuring, Apache-2.0.
   https://github.com/the-omega-institute/trureturing/blob/47c93c71386f1c9ca80eb22dd7dc9c7fb3576889/D5/S3/Quantum/Entanglement/TwoQubitBinegativityLowerBound.lean
   The definitions, product-span argument and partial transpose transport are supplied
   by the independently developed helpers for this topic. The scalar and Schmidt
   constraints and their combination follow the cited fixed-negativity proof.
   License: https://www.apache.org/licenses/LICENSE-2.0 -/

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators Kronecker
namespace BinegativityStudy

private def rankOneDensity (v : Q → ℂ) : GirardGourTwoQubitMatrix := vecMulVec v (star v)


/-- The principal-minor constraint forces the sharp lower bound on the Schmidt product. -/
private theorem scalar_bound (ν x s : ℝ) (hν : 0 < ν) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (hs : 0 ≤ s)
    (hminor : ν * (2 * x + ν) ≤ (1 - x) ^ 2)
    (hschmidt : ν * (2 * x + ν) ≤ s ^ 2 * (x + ν) ^ 2) :
    let c := Real.sqrt (2 * ν * (ν + 1)) - ν
    c / Real.sqrt ((1 - c) ^ 2 + c ^ 2) ≤ s := by
  dsimp only
  let r := Real.sqrt (2 * ν * (ν + 1))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 2 * ν * (ν + 1) := Real.sq_sqrt (by positivity)
  have hν1 : ν ≤ 1 := by nlinarith [sq_nonneg x, mul_nonneg hν.le hx]
  have hνr : ν < r := by nlinarith
  have hr1 : r ≤ 1 + ν := by nlinarith
  have hxq : x ≤ 1 + ν - r := by
    have hsq : r ^ 2 ≤ (1 + ν - x) ^ 2 := by nlinarith
    have hright : 0 ≤ 1 + ν - x := by linarith
    nlinarith
  have hden : Real.sqrt ((1 - (r - ν)) ^ 2 + (r - ν) ^ 2) = 1 + 2 * ν - r := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith)).mpr
    nlinarith only [hrsq]
  change (r - ν) / Real.sqrt ((1 - (r - ν)) ^ 2 + (r - ν) ^ 2) ≤ s
  rw [hden]
  have hD : 0 < 1 + 2 * ν - r := by linarith
  have hX : 0 < x + ν := by positivity
  have hfrac : x / (x + ν) ≤ (1 + ν - r) / (1 + 2 * ν - r) := by
    apply (div_le_div_iff₀ hX hD).mpr
    nlinarith
  have hfrac0 : 0 ≤ x / (x + ν) := div_nonneg hx hX.le
  have hfrac1 : 0 ≤ (1 + ν - r) / (1 + 2 * ν - r) :=
    div_nonneg (by linarith) hD.le
  have hfrac_sq := (sq_le_sq₀ hfrac0 hfrac1).mpr hfrac
  have hleft : 1 - (x / (x + ν)) ^ 2 ≤ s ^ 2 := by
    apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hX))
    calc
      (1 - (x / (x + ν)) ^ 2) * (x + ν) ^ 2 = ν * (2 * x + ν) := by
        field_simp [ne_of_gt hX]
        ring
      _ ≤ s ^ 2 * (x + ν) ^ 2 := hschmidt
  have hright : ((r - ν) / (1 + 2 * ν - r)) ^ 2 =
      1 - ((1 + ν - r) / (1 + 2 * ν - r)) ^ 2 := by
    rw [eq_sub_iff_add_eq, div_pow, div_pow, ← add_div]
    apply (div_eq_one_iff_eq (pow_ne_zero 2 (ne_of_gt hD))).mpr
    nlinarith only [hrsq]
  have hquot0 : 0 ≤ (r - ν) / (1 + 2 * ν - r) :=
    div_nonneg (by linarith) hD.le
  apply (sq_le_sq₀ hquot0 hs).mp
  rw [hright]
  linarith

private theorem nonnegative_trace_negPart
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : 0 ≤ (A⁻).trace.re :=
  (RCLike.nonneg_iff.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)).trace_nonneg).1

/-- A positive partial transpose gives the zero endpoint of the bound. -/
private theorem zero_case (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hzero : 2 * ((girardGourPartialTranspose σ)⁻).trace.re = 0) :
    let ν := 2 * ((girardGourPartialTranspose σ)⁻).trace.re
    let c := Real.sqrt (2 * ν * (ν + 1)) - ν
    ν / 2 * (1 + c / Real.sqrt ((1 - c) ^ 2 + c ^ 2)) ≤ girardGourBinegativity σ := by
  dsimp only
  rw [hzero]
  simp only [zero_mul, zero_div, mul_zero]
  unfold girardGourBinegativity
  have hfirst := nonnegative_trace_negPart (girardGourPartialTranspose σ)
  have hsecond := nonnegative_trace_negPart (girardGourPartialTranspose ((girardGourPartialTranspose σ)⁻))
  linarith

/-- The negative partial-transpose trace of a vector in Schmidt coordinates. -/
private theorem schmidt_negative_trace (l α β : ℝ) (hl : 0 ≤ l)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((girardGourPartialTranspose ((l : ℂ) • rankOneDensity (vec4 α 0 0 β)))⁻).trace.re =
      l * α * β := by
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((l * α ^ 2 : ℝ) : ℂ) • rankOneDensity (vec4 1 0 0 0) +
    ((l * β ^ 2 : ℝ) : ℂ) • rankOneDensity (vec4 0 0 0 1) +
    ((l * α * β / 2 : ℝ) : ℂ) • rankOneDensity (vec4 0 1 1 0)
  let Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((l * α * β / 2 : ℝ) : ℂ) • rankOneDensity (vec4 0 1 (-1) 0)
  have hpsd (v : Fin 2 × Fin 2 → ℂ) (r : ℝ) (hr : 0 ≤ r) :
      ((r : ℂ) • rankOneDensity v).PosSemidef := by
    exact (posSemidef_vecMulVec_self_star v).smul (Complex.zero_le_real.mpr hr)
  have hP : 0 ≤ P := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    exact ((hpsd _ _ (mul_nonneg hl (sq_nonneg α))).add
      (hpsd _ _ (mul_nonneg hl (sq_nonneg β)))).add
        (hpsd _ _ (by positivity))
  have hQ : 0 ≤ Q := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    exact hpsd _ _ (by positivity)
  have hsplit : girardGourPartialTranspose ((l : ℂ) • rankOneDensity (vec4 α 0 0 β)) = P - Q := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [girardGourPartialTranspose, P, Q, rankOneDensity, vec4, vecMulVec_apply,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div] <;> ring
    all_goals simp
  have horth : P * Q = 0 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [P, Q, rankOneDensity, vec4, vecMulVec_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [(CFC.posPart_negPart_unique hsplit horth hP hQ).2]
  simp [Q, rankOneDensity, vec4, vecMulVec_apply, Matrix.trace,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re]

/-- Positivity and the negative-eigenvector equations in Schmidt coordinates. -/
private theorem schmidt_constraints
    (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hτ : girardGourIsDensity τ)
    (l α β : ℝ) (hl : 0 < l) (hα : 0 < α) (hβ : 0 < β)
    (hnorm : α ^ 2 + β ^ 2 = 1)
    (heigen : girardGourPartialTranspose τ *ᵥ vec4 α 0 0 β =
      (-l : ℂ) • vec4 α 0 0 β) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      (2 * l) * (2 * x + 2 * l) ≤ (1 - x) ^ 2 ∧
      (2 * l) * (2 * x + 2 * l) ≤ (2 * α * β) ^ 2 * (x + 2 * l) ^ 2 := by
  let a := (τ (0, 0) (0, 0)).re
  let b := (τ (0, 1) (0, 1)).re
  let e := (τ (1, 0) (1, 0)).re
  let d := (τ (1, 1) (1, 1)).re
  let u := -(τ (0, 1) (1, 0)).re
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp hτ.1.diag_nonneg).1
  have hb : 0 ≤ b := (Complex.nonneg_iff.mp hτ.1.diag_nonneg).1
  have he : 0 ≤ e := (Complex.nonneg_iff.mp hτ.1.diag_nonneg).1
  have hd : 0 ≤ d := (Complex.nonneg_iff.mp hτ.1.diag_nonneg).1
  have htrace : a + b + e + d = 1 := by
    have ht := congrArg Complex.re hτ.2
    simpa [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.diag, a, b, e, d, add_assoc] using ht
  have hsym : (τ (1, 0) (0, 1)).re = (τ (0, 1) (1, 0)).re := by
    have ht := congrArg Complex.re (hτ.1.isHermitian.apply (0, 1) (1, 0))
    simpa using ht
  have hA : (a + l) * α = u * β := by
    have ht := congrArg Complex.re (congrFun heigen (0, 0))
    simp [girardGourPartialTranspose, Matrix.mulVec, dotProduct, vec4,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re] at ht
    dsimp [a, u]
    nlinarith only [ht]
  have hD : (d + l) * β = u * α := by
    have ht := congrArg Complex.re (congrFun heigen (1, 1))
    simp [girardGourPartialTranspose, Matrix.mulVec, dotProduct, vec4,
      Fintype.sum_prod_type, Fin.sum_univ_two, hsym] at ht
    dsimp [d, u]
    nlinarith only [ht]
  have hu : 0 < u := by nlinarith [mul_pos (by linarith : 0 < a + l) hα]
  have hupper : 2 * u ≤ 1 - (a + d) := by
    have ht := (Complex.nonneg_iff.mp
      (hτ.1.dotProduct_mulVec_nonneg (vec4 0 1 1 0))).1
    simp [Matrix.mulVec, dotProduct, vec4, Fintype.sum_prod_type, Fin.sum_univ_two,
      hsym] at ht
    dsimp [u, a, b, e, d] at *
    linarith
  have hprod : u ^ 2 = (a + l) * (d + l) := by
    have hz : ((a + l) * (d + l) - u ^ 2) * (α * β) = 0 := by
      calc
        _ = ((a + l) * α) * ((d + l) * β) - (u * β) * (u * α) := by ring
        _ = 0 := by rw [hA, hD]; ring
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (mul_pos hα hβ)))).symm
  have hsum : (2 * α * β) * (a + d + 2 * l) = 2 * u := by
    calc
      _ = 2 * (((a + l) * α) * β + ((d + l) * β) * α) := by ring
      _ = 2 * u * (α ^ 2 + β ^ 2) := by rw [hA, hD]; ring
      _ = 2 * u := by rw [hnorm]; ring
  have hsq : (2 * α * β) ^ 2 * (a + d + 2 * l) ^ 2 = 4 * u ^ 2 := by
    nlinarith only [congrArg (fun t : ℝ => t ^ 2) hsum]
  refine ⟨a + d, by positivity, by linarith, ?_, ?_⟩
  · nlinarith [mul_nonneg ha hd]
  · nlinarith [mul_nonneg ha hd]

/-- Spectral negative parts commute with unitary conjugation. -/
private theorem negPart_conjugate
    (A U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ)⁻ = U * A⁻ * Uᴴ := by
  have hsplit : U * A * Uᴴ = U * A⁺ * Uᴴ - U * A⁻ * Uᴴ := by
    rw [← sub_mul, ← mul_sub, CFC.posPart_sub_negPart A hA]
  have horth : (U * A⁺ * Uᴴ) * (U * A⁻ * Uᴴ) = 0 := by
    calc
      _ = U * A⁺ * (Uᴴ * U) * A⁻ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (A⁺ * A⁻) * Uᴴ := by
        rw [hU]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [CFC.posPart_mul_negPart]; simp
  exact (CFC.posPart_negPart_unique hsplit horth
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)).mul_mul_conjTranspose_same U).nonneg
    ((Matrix.nonneg_iff_posSemidef.mp
      (CFC.negPart_nonneg A)).mul_mul_conjTranspose_same U).nonneg).2

private theorem trace_conjugate (A U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : Uᴴ * U = 1) : (U * A * Uᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- Both traces defining girardGourBinegativity are invariant under local unitaries. -/
private theorem local_invariance
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : σ.IsHermitian)
    (U V : Matrix.unitaryGroup (Fin 2) ℂ) :
    let K := Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
      (V : Matrix (Fin 2) (Fin 2) ℂ)
    ((girardGourPartialTranspose (K * σ * Kᴴ))⁻).trace.re = ((girardGourPartialTranspose σ)⁻).trace.re ∧
      girardGourBinegativity (K * σ * Kᴴ) = girardGourBinegativity σ := by
  let K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
  let L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
      ((V : Matrix (Fin 2) (Fin 2) ℂ).map star)
  have hK : Kᴴ * K = 1 := by
    exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.kronecker_mem_unitary U.property V.property)
  have hL : Lᴴ * L = 1 := by
    exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.kronecker_mem_unitary U.property
      (Matrix.map_star_mem_unitaryGroup_iff.mpr V.property))
  have hpt : girardGourPartialTranspose (K * σ * Kᴴ) = L * girardGourPartialTranspose σ * Lᴴ :=
    pt_kron σ U V
  have hneg : (girardGourPartialTranspose (K * σ * Kᴴ))⁻ = L * (girardGourPartialTranspose σ)⁻ * Lᴴ := by
    rw [hpt, negPart_conjugate _ L (by ext ⟨i, j⟩ ⟨k, l⟩; exact hσ.apply (i, l) (k, j)) hL]
  have hptneg : girardGourPartialTranspose (L * (girardGourPartialTranspose σ)⁻ * Lᴴ) =
      K * girardGourPartialTranspose (girardGourPartialTranspose σ)⁻ * Kᴴ := by
    have hbar : ((V : Matrix (Fin 2) (Fin 2) ℂ).map star).map star =
        (V : Matrix (Fin 2) (Fin 2) ℂ) := by ext i j; simp
    simpa only [L, K, Matrix.kronecker, hbar] using
      pt_kron (girardGourPartialTranspose σ)⁻ U
        ((V : Matrix (Fin 2) (Fin 2) ℂ).map star)
  have hdouble : (girardGourPartialTranspose (L * (girardGourPartialTranspose σ)⁻ * Lᴴ))⁻ =
      K * (girardGourPartialTranspose (girardGourPartialTranspose σ)⁻)⁻ * Kᴴ := by
    rw [hptneg, negPart_conjugate _ K
      (by
        ext ⟨i, j⟩ ⟨k, l⟩
        exact (Matrix.nonneg_iff_posSemidef.mp
          (CFC.negPart_nonneg (girardGourPartialTranspose σ))).isHermitian.apply (i, l) (k, j)) hK]
  change ((girardGourPartialTranspose (K * σ * Kᴴ))⁻).trace.re = _ ∧
    girardGourBinegativity (K * σ * Kᴴ) = _
  constructor
  · rw [hneg, trace_conjugate _ L hL]
  · unfold girardGourBinegativity
    rw [hneg, hdouble, trace_conjugate _ L hL, trace_conjugate _ K hK]

/-- The negative component of an entangled two-qubit partial transpose has rank one. -/
private theorem negative_component
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : girardGourIsDensity σ)
    (hν : 0 < 2 * ((girardGourPartialTranspose σ)⁻).trace.re) :
    ∃ (l : ℝ) (v : Fin 2 × Fin 2 → ℂ), 0 < l ∧ star v ⬝ᵥ v = 1 ∧
      girardGourPartialTranspose σ *ᵥ v = (-l : ℂ) • v ∧
      (girardGourPartialTranspose σ)⁻ = (l : ℂ) • rankOneDensity v ∧
      ((girardGourPartialTranspose σ)⁻).trace.re = l := by
  classical
  let hA : (girardGourPartialTranspose σ).IsHermitian := by
    ext ⟨i, j⟩ ⟨k, l⟩
    exact hσ.1.isHermitian.apply (i, l) (k, j)
  obtain ⟨i, hi⟩ : ∃ i, hA.eigenvalues i < 0 := by
    by_contra hall
    push Not at hall
    have hpositive := hA.posSemidef_iff_eigenvalues_nonneg.mpr hall
    have hz := (CFC.negPart_eq_zero_iff (girardGourPartialTranspose σ) hA).mpr hpositive.nonneg
    simp [hz] at hν
  let v : Fin 2 × Fin 2 → ℂ := hA.eigenvectorBasis i
  have hv : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have hparts (j : Fin 2 × Fin 2) : (hA.eigenvalues j)⁻ =
      if j = i then -hA.eigenvalues i else 0 := by
    by_cases hji : j = i
    · subst j
      simp [negPart_eq_neg.mpr hi.le]
    · have hj : 0 ≤ hA.eigenvalues j := by
        by_contra hn
        exact hji (negative_eigenvalue_unique σ hσ.1 hA j i (lt_of_not_ge hn) hi)
      simp [hji, negPart_eq_zero.mpr hj]
  have hneg : (girardGourPartialTranspose σ)⁻ = (-hA.eigenvalues i : ℂ) • rankOneDensity v := by
    rw [CFC.negPart_def, cfcₙ_eq_cfc, hA.cfc_eq]
    ext a b
    simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
      Matrix.diagonal, Function.comp_def, hparts, apply_ite, ite_mul,
      rankOneDensity, Matrix.vecMulVec_apply, v, mul_assoc]
    ring
  refine ⟨-hA.eigenvalues i, v, by linarith, hv, ?_, ?_, ?_⟩
  · funext k
    simpa [v, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using
      congrFun (hA.mulVec_eigenvectorBasis i) k
  · simpa only [Complex.ofReal_neg] using hneg
  · rw [hneg, Matrix.trace_smul, rankOneDensity, Matrix.trace_vecMulVec, dotProduct_comm, hv]
    simp [smul_eq_mul]

/-- The negative component can be transported to a unit Schmidt vector. -/
private theorem schmidt_reduction
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : girardGourIsDensity σ)
    (hν : 0 < 2 * ((girardGourPartialTranspose σ)⁻).trace.re) :
    ∃ (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (l α β : ℝ),
      girardGourIsDensity τ ∧ 0 < l ∧ 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧
      girardGourPartialTranspose τ *ᵥ vec4 α 0 0 β = (-l : ℂ) • vec4 α 0 0 β ∧
      (girardGourPartialTranspose τ)⁻ = (l : ℂ) • rankOneDensity (vec4 α 0 0 β) ∧
      ((girardGourPartialTranspose σ)⁻).trace.re = l ∧ girardGourBinegativity σ = girardGourBinegativity τ := by
  obtain ⟨l, v, hl, hv, heig, hneg, htrace⟩ := negative_component σ hσ hν
  let A : Matrix (Fin 2) (Fin 2) ℂ := fun i j => v (i, j)
  let H : (Aᴴ * A).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self A.conjTranspose
  obtain ⟨U, W, hsvd⟩ :=
    D5.S3.Quantum.Foundation.FiniteTraceDistance.exists_svd_sqrt_eigenvalues A
  let α := Real.sqrt (H.eigenvalues 0)
  let β := Real.sqrt (H.eigenvalues 1)
  let ψ := vec4 α 0 0 β
  let K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ)
  let L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
      ((W : Matrix (Fin 2) (Fin 2) ℂ).map star)
  have hKmem : K ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    Matrix.kronecker_mem_unitary U.property W.property
  have hLmem : L ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    Matrix.kronecker_mem_unitary U.property
      (Matrix.map_star_mem_unitaryGroup_iff.mpr W.property)
  have hKright : K * Kᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hKmem
  have hLleft : Lᴴ * L = 1 := Matrix.mem_unitaryGroup_iff'.mp hLmem
  have hLright : L * Lᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hLmem
  have hdiag : (fun i => (Real.sqrt (H.eigenvalues i) : ℂ)) = ![(α : ℂ), (β : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  change A = (U : Matrix (Fin 2) (Fin 2) ℂ) *
    diagonal (fun i => (Real.sqrt (H.eigenvalues i) : ℂ)) *
    (W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ at hsvd
  rw [hdiag] at hsvd
  have hvsch : v = L *ᵥ ψ := by
    funext ⟨i, j⟩
    have ht := congrFun (congrFun hsvd i) j
    simp [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at ht
    change v (i, j) = _ at ht
    simp [L, ψ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, vec4]
    linear_combination ht
  have hLv : Lᴴ *ᵥ v = ψ := by
    rw [hvsch, Matrix.mulVec_mulVec, hLleft, Matrix.one_mulVec]
  have hψnorm : star ψ ⬝ᵥ ψ = 1 := by
    calc
      _ = star (L *ᵥ ψ) ⬝ᵥ (L *ᵥ ψ) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hLleft, Matrix.one_mulVec]
      _ = 1 := by rw [← hvsch]; exact hv
  have hn : α ^ 2 + β ^ 2 = 1 := by
    have ht := congrArg Complex.re hψnorm
    simp [ψ, vec4, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at ht
    nlinarith only [ht]
  let τ := Kᴴ * σ * K
  have hτ : girardGourIsDensity τ := by
    constructor
    · simpa only [τ, Matrix.conjTranspose_conjTranspose] using
        hσ.1.mul_mul_conjTranspose_same Kᴴ
    · simpa only [τ, Matrix.conjTranspose_conjTranspose, hσ.2] using
        trace_conjugate σ Kᴴ (by simpa using hKright)
  have hbar : ((W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).map star =
      (((W : Matrix (Fin 2) (Fin 2) ℂ).map star)ᴴ) := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hpt : girardGourPartialTranspose τ = Lᴴ * girardGourPartialTranspose σ * L := by
    have ht := pt_kron σ
      ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ((W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
    simpa only [τ, K, L, Matrix.kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, hbar] using ht
  have hψeig : girardGourPartialTranspose τ *ᵥ ψ = (-l : ℂ) • ψ := by
    rw [hpt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hvsch,
      heig, Matrix.mulVec_smul, hLv]
  have hrow : star v ᵥ* L = star ψ := by
    have ht := Matrix.vecMul_conjTranspose Lᴴ (star v)
    simpa only [Matrix.conjTranspose_conjTranspose, star_star, hLv] using ht
  have houter : Lᴴ * rankOneDensity v * L = rankOneDensity ψ := by
    rw [rankOneDensity, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hLv, hrow,
      rankOneDensity]
  have hτneg : (girardGourPartialTranspose τ)⁻ = (l : ℂ) • rankOneDensity ψ := by
    have ht := negPart_conjugate (girardGourPartialTranspose σ) Lᴴ
      (by ext ⟨i, j⟩ ⟨k, l⟩; exact hσ.1.isHermitian.apply (i, l) (k, j)) (by simpa using hLright)
    simp only [Matrix.conjTranspose_conjTranspose] at ht
    rw [hpt, ht, hneg, Matrix.mul_smul, Matrix.smul_mul, houter]
  have hbineg : girardGourBinegativity σ = girardGourBinegativity τ := by
    have ht := (local_invariance σ hσ.1.isHermitian (star U) (star W)).2
    simpa only [τ, K, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose] using ht.symm
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have hαpos : 0 < α := by
    by_contra h
    have hz : α = 0 := le_antisymm (le_of_not_gt h) hα
    have hb : 0 < β := by nlinarith only [hn, hβ, hz]
    have ht := congrArg Complex.re (congrFun hψeig (1, 1))
    simp [ψ, vec4, girardGourPartialTranspose, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, hz, Complex.mul_re] at ht
    have hd : 0 ≤ (τ (1, 1) (1, 1)).re :=
      (Complex.nonneg_iff.mp hτ.1.diag_nonneg).1
    nlinarith [mul_pos (by linarith : 0 < (τ (1, 1) (1, 1)).re + l) hb]
  have hβpos : 0 < β := by
    by_contra h
    have hz : β = 0 := le_antisymm (le_of_not_gt h) hβ
    have ha : 0 < α := by nlinarith only [hn, hα, hz]
    have ht := congrArg Complex.re (congrFun hψeig (0, 0))
    simp [ψ, vec4, girardGourPartialTranspose, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, hz, Complex.mul_re] at ht
    have hd : 0 ≤ (τ (0, 0) (0, 0)).re :=
      (Complex.nonneg_iff.mp hτ.1.diag_nonneg).1
    nlinarith [mul_pos (by linarith : 0 < (τ (0, 0) (0, 0)).re + l) ha]
  exact ⟨τ, l, α, β, hτ, hl, hαpos, hβpos, hn, hψeig, hτneg, htrace, hbineg⟩

private theorem positive_case
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : girardGourIsDensity σ)
    (hν : 0 < 2 * ((girardGourPartialTranspose σ)⁻).trace.re) :
    ∃ x s : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ s ∧
      (2 * ((girardGourPartialTranspose σ)⁻).trace.re) *
        (2 * x + 2 * ((girardGourPartialTranspose σ)⁻).trace.re) ≤ (1 - x) ^ 2 ∧
      (2 * ((girardGourPartialTranspose σ)⁻).trace.re) *
        (2 * x + 2 * ((girardGourPartialTranspose σ)⁻).trace.re) ≤
          s ^ 2 * (x + 2 * ((girardGourPartialTranspose σ)⁻).trace.re) ^ 2 ∧
      girardGourBinegativity σ = ((girardGourPartialTranspose σ)⁻).trace.re * (1 + s) := by
  obtain ⟨τ, l, α, β, hτ, hl, hα, hβ, hn, hev, hneg, htrace, hbineg⟩ :=
    schmidt_reduction σ hσ hν
  obtain ⟨x, hx, hx1, hm, hs⟩ := schmidt_constraints τ hτ l α β hl hα hβ hn hev
  refine ⟨x, 2 * α * β, hx, hx1, by positivity, ?_, ?_, ?_⟩
  · simpa only [htrace] using hm
  · simpa only [htrace] using hs
  · rw [htrace, hbineg, girardGourBinegativity, hneg,
      schmidt_negative_trace l α β hl.le hα.le hβ.le]
    have ht : (((l : ℂ) • rankOneDensity (vec4 α 0 0 β)).trace).re = l := by
      simp [rankOneDensity, vec4, Matrix.trace, vecMulVec_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Complex.mul_re]
      nlinarith only [congrArg (fun t : ℝ => l * t) hn]
    rw [ht]
    ring

/-- The two-qubit girardGourBinegativity is bounded below by the Girard–Gour curve. -/
theorem fixed_negativity_bound (σ : GirardGourTwoQubitMatrix) (hσ : girardGourIsDensity σ) :
    let ν := 2 * ((girardGourPartialTranspose σ)⁻).trace.re
    let c := Real.sqrt (2 * ν * (ν + 1)) - ν
    ν / 2 * (1 + c / Real.sqrt ((1 - c) ^ 2 + c ^ 2)) ≤ girardGourBinegativity σ := by
  by_cases hzero : 2 * ((girardGourPartialTranspose σ)⁻).trace.re = 0
  · exact zero_case σ hzero
  · have hν : 0 < 2 * ((girardGourPartialTranspose σ)⁻).trace.re :=
      lt_of_le_of_ne (mul_nonneg (by norm_num) (nonnegative_trace_negPart _))
        (Ne.symm hzero)
    obtain ⟨x, s, hx, hx1, hs, hminor, hschmidt, hbineg⟩ := positive_case σ hσ hν
    have hbound := scalar_bound _ x s hν hx hx1 hs hminor hschmidt
    dsimp only at hbound ⊢
    rw [hbineg]
    nlinarith


lemma negativity_le_one (σ : GirardGourTwoQubitMatrix) (hσ : girardGourIsDensity σ) :
    2*((girardGourPartialTranspose σ)⁻).trace.re ≤ 1 := by
  let n := 2*((girardGourPartialTranspose σ)⁻).trace.re
  have hn : 0 ≤ n := mul_nonneg (by norm_num) (nonnegative_trace_negPart _)
  by_cases hz : n=0
  · change n ≤ 1
    linarith
  have hp : 0<n := lt_of_le_of_ne hn (Ne.symm hz)
  obtain ⟨x,s,hx,hx1,hs,hm,hsch,hb⟩ := positive_case σ hσ hp
  change n*(2*x+n) ≤ (1-x)^2 at hm
  change n ≤ 1
  nlinarith [sq_nonneg x,mul_nonneg hn hx]

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma upper_positive (c : ℝ) (hc' : c≤1) : 0 < (Real.sqrt ((1-c)^2+c^2)+(1-c))/2 := by
  have hp : 0 < (1-c)^2+c^2 := by nlinarith [sq_nonneg (c-1/2)]
  have := Real.sqrt_pos.mpr hp
  linarith

lemma scalar_parameters (c : ℝ) (_hc : 0≤c) (hc' : c≤1) :
    let s := 1-c
    let h := c/2
    let r := Real.sqrt (s^2+c^2)
    let u := (r+s)/2
    let l := (r-s)/2
    0<u ∧ 0≤l ∧ 0<r ∧ u*l=h^2 ∧ u-l=s ∧ u+l=r := by
  dsimp only
  have hp : 0 < (1-c)^2+c^2 := by nlinarith [sq_nonneg (c-1/2)]
  have hr := Real.sqrt_pos.mpr hp
  have hs := Real.sq_sqrt hp.le
  have hl : 1-c≤Real.sqrt ((1-c)^2+c^2) := by
    apply (Real.le_sqrt (by linarith) (by positivity)).mpr
    linarith [sq_nonneg c]
  refine ⟨upper_positive c hc',by linarith,hr,?_,by ring,by ring⟩
  nlinarith

lemma block_spectral (c u l h : ℝ) (hC : 0≤c) (hu : 0<u) (hl : 0≤l) (he : u*l=h^2) (hc : h=c/2) (hs : u-l=1-c) :
    let D := u^2+h^2
    let P := ((c/2:ℝ):ℂ) • evenProject 1 0 + ((c/2:ℝ):ℂ) • evenProject 0 1 + ((u/D:ℝ):ℂ) • oddProject h u
    let N := ((l/D:ℝ):ℂ) • oddProject u (-h)
    girardGourPartialTranspose (girardGourSigma c) = P-N ∧ P*N=0 ∧ 0≤P ∧ 0≤N := by
  dsimp only
  have hD : 0<u^2+h^2 := by positivity
  have hdC : (u:ℂ)^2+(h:ℂ)^2 ≠ 0 := by exact_mod_cast hD.ne'
  have heC : (u:ℂ)*(l:ℂ)=(h:ℂ)^2 := by exact_mod_cast he
  have hcC : (h:ℂ)=(c:ℂ)/2 := by exact_mod_cast hc
  have hsC : (u:ℂ)-(l:ℂ)=1-(c:ℂ) := by exact_mod_cast hs
  have e₁ : (0:ℂ) = (u:ℂ) * (h:ℂ)^2 * ((u:ℂ)^2+(h:ℂ)^2)⁻¹ -
      (u:ℂ)^2 * (l:ℂ) * ((u:ℂ)^2+(h:ℂ)^2)⁻¹ := by rw [←heC]; ring
  have e₂ : (c:ℂ) = (u:ℂ)*(h:ℂ)*(l:ℂ)*((u:ℂ)^2+(h:ℂ)^2)⁻¹*2 +
      (u:ℂ)^2*(h:ℂ)*((u:ℂ)^2+(h:ℂ)^2)⁻¹*2 := by
    rw [←heC,show (c:ℂ)=2*(h:ℂ) by linear_combination -2*hcC]
    field_simp [show (u:ℂ)^2+(u:ℂ)*(l:ℂ)≠0 by rwa [heC]]
    <;> ring
  have e₃ : 1-(c:ℂ) = (u:ℂ)^3*((u:ℂ)^2+(h:ℂ)^2)⁻¹ -
      (h:ℂ)^2*(l:ℂ)*((u:ℂ)^2+(h:ℂ)^2)⁻¹ := by
    rw [←hsC,←heC]
    field_simp [show (u:ℂ)^2+(u:ℂ)*(l:ℂ)≠0 by rwa [heC]]
    <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [sigma_pt]
    ext ⟨i,j⟩ ⟨k,v⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases v <;>
      simp [block,vec4,evenProject,oddProject,project,Matrix.vecMulVec_apply,Complex.ofReal_div,Complex.ofReal_pow] <;>
      push_cast <;>
      ring_nf <;>
      first | linear_combination e₁ | linear_combination e₂ / 2 | linear_combination e₃
  · simp only [add_mul,smul_mul_assoc,mul_smul_comm,even_odd_mul,smul_zero,zero_add]
    have horth : oddProject h u * oddProject u (-h)=0 := odd_project_orth h u
    rw [horth,smul_zero,smul_zero]
  · apply Matrix.nonneg_iff_posSemidef.mpr
    exact ((project_psd _ _ _ _ _ (by positivity)).add (project_psd _ _ _ _ _ (by positivity))).add
      (project_psd _ _ _ _ _ (by positivity))
  · exact Matrix.nonneg_iff_posSemidef.mpr (project_psd _ _ _ _ _ (by positivity))

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma odd_trace (a b t : ℝ) : (((t:ℂ) • oddProject a b).trace).re=t*(a^2+b^2) := by
  simp [oddProject,project,vec4,Matrix.trace,Matrix.vecMulVec_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re]
  ring

lemma sigma_binegativity (c : ℝ) (hc : 0≤c) (hc' : c≤1) :
    girardGourBinegativity (girardGourSigma c)=girardGourFixedConcurrenceBound c := by
  let r := Real.sqrt ((1-c)^2+c^2)
  let u := (r+(1-c))/2
  let l := (r-(1-c))/2
  let h := c/2
  obtain ⟨hu,hl,hr,he,hs,hsum⟩ : 0<u ∧ 0≤l ∧ 0<r ∧ u*l=h^2 ∧ u-l=1-c ∧ u+l=r := scalar_parameters c hc hc'
  have hh : 0≤h := by dsimp [h]; positivity
  let D := u^2+h^2
  have hd : 0<D := by dsimp [D]; positivity
  have hD : D=u*r := by dsimp [D]; nlinarith [congrArg (fun z : ℝ => u*z) hsum]
  obtain ⟨hsplit,horth,hpos,hneg⟩ := block_spectral c u l h hc hu hl he rfl hs
  have hN : (girardGourPartialTranspose (girardGourSigma c))⁻ = ((l/D:ℝ):ℂ) • oddProject u (-h) :=
    (CFC.posPart_negPart_unique hsplit horth hpos hneg).2
  have htrace : (((l/D:ℝ):ℂ) • oddProject u (-h)).trace.re=l := by
    rw [odd_trace,neg_sq]
    change l/D*D=l
    field_simp
  rw [girardGourBinegativity,hN,htrace,odd_pt_neg_trace u h (l/D) hu.le hh (by positivity)]
  have hfrac : l/D*u*h=l*h/r := by
    rw [hD]
    field_simp
  rw [hfrac]
  unfold girardGourFixedConcurrenceBound girardGourNuAtConcurrence
  change l + 2*(l*h/r) = (r-(1-c))/2 * (1+c/r)
  dsimp only [l,h]
  ring

lemma sigma_attains (c : ℝ) (hc : 0≤c) (hc' : c≤1) :
    girardGourIsDensity (girardGourSigma c) ∧ girardGourConcurrence (girardGourSigma c)=c ∧
    girardGourBinegativity (girardGourSigma c)=girardGourFixedConcurrenceBound c :=
  ⟨sigma_density c hc hc',sigma_concurrence c hc hc',sigma_binegativity c hc hc'⟩

end BinegativityStudy
