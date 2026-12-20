import Target
import Mathlib
import D5.S3.Quantum.Foundation.FiniteTraceDistance
import MatrixBounds

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

abbrev Herm (ι : Type*) := selfAdjoint (Matrix ι ι ℂ)

noncomputable def adjointEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    skewAdjoint (Matrix ι ι ℂ) ≃ₗ[ℝ] Herm ι :=
  LinearEquiv.ofBijective skewAdjoint.negISMul (by
    constructor
    · intro x y h
      apply Subtype.ext
      have hx := skewAdjoint.I_smul_neg_I x
      have hy := skewAdjoint.I_smul_neg_I y
      rw [h] at hx
      exact hx.symm.trans hy
    · intro x
      refine ⟨⟨Complex.I • (x:Matrix ι ι ℂ),?_⟩,?_⟩
      · exact (Complex.isSelfAdjoint_I_smul_iff_mem_skewAdjoint).mp (by simpa using x.property)
      · apply Subtype.ext
        change (-Complex.I) • (Complex.I • (x:Matrix ι ι ℂ))=(x:Matrix ι ι ℂ)
        rw [smul_smul]
        simp)

lemma herm_finrank (ι : Type*) [Fintype ι] [DecidableEq ι] : Module.finrank ℝ (Herm ι)=Fintype.card ι^2 := by
  letI : Module.Finite ℝ (Herm ι) := by
    change Module.Finite ℝ (selfAdjoint.submodule ℝ (Matrix ι ι ℂ))
    infer_instance
  letI : Module.Finite ℝ (skewAdjoint (Matrix ι ι ℂ)) := by
    change Module.Finite ℝ (skewAdjoint.submodule ℝ (Matrix ι ι ℂ))
    infer_instance
  have h := (StarModule.decomposeProdAdjoint (R:=ℝ) (Matrix ι ι ℂ)).finrank_eq
  rw [Module.finrank_prod,(adjointEquiv ι).finrank_eq,Module.finrank_matrix,Complex.finrank_real_complex] at h
  nlinarith

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def compressInto (W : Matrix ι κ ℂ) : Herm κ →ₗ[ℝ] Herm ι where
  toFun X := ⟨W*(X:Matrix κ κ ℂ)*Wᴴ,by
    change (W*(X:Matrix κ κ ℂ)*Wᴴ)ᴴ=W*(X:Matrix κ κ ℂ)*Wᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    have hx : (X:Matrix κ κ ℂ)ᴴ=X := X.property
    rw [hx,Matrix.mul_assoc]⟩
  map_add' X Y := by
    apply Subtype.ext
    change W*((X:Matrix κ κ ℂ)+(Y:Matrix κ κ ℂ))*Wᴴ=W*(X:Matrix κ κ ℂ)*Wᴴ+W*(Y:Matrix κ κ ℂ)*Wᴴ
    rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' r X := by
    apply Subtype.ext
    change W*(r • (X:Matrix κ κ ℂ))*Wᴴ=r • (W*(X:Matrix κ κ ℂ)*Wᴴ)
    rw [Matrix.mul_smul,Matrix.smul_mul]

lemma compressInto_injective (W : Matrix ι κ ℂ) (hW : Wᴴ*W=1) : Function.Injective (compressInto W) := by
  intro X Y h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  change W*(X:Matrix κ κ ℂ)*Wᴴ=W*(Y:Matrix κ κ ℂ)*Wᴴ at he
  have H := congrArg (fun M : Matrix ι ι ℂ => Wᴴ*M*W) he
  have hc (Z : Matrix κ κ ℂ) : Wᴴ*(W*Z*Wᴴ)*W=Z := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hW,Matrix.one_mul,Matrix.mul_assoc,hW,Matrix.mul_one]
  rwa [hc,hc] at H

lemma compressInto_rank (W : Matrix ι κ ℂ) (hW : Wᴴ*W=1) :
    Module.finrank ℝ (LinearMap.range (compressInto W))=Fintype.card κ^2 := by
  rw [←(LinearEquiv.ofInjective (compressInto W) (compressInto_injective W hW)).finrank_eq,herm_finrank]

noncomputable def coordInclusion (s : Finset ι) : Matrix ι s ℂ := fun i j => if i=j.1 then 1 else 0

lemma coordIsometry (s : Finset ι) : (coordInclusion s)ᴴ * coordInclusion s=1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases hij:i=j
  · subst j
    rw [Finset.sum_eq_single i.1]
    · simp [coordInclusion,Matrix.conjTranspose_apply]
    · intro k _ hk; simp [coordInclusion,Matrix.conjTranspose_apply,hk]
    · simp
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro k _
    have hne : i.1≠j.1 := fun h => hij (Subtype.ext h)
    by_cases hk:k=i.1
    · simp [coordInclusion,Matrix.conjTranspose_apply,hk,hne]
    · simp [coordInclusion,Matrix.conjTranspose_apply,hk]

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

noncomputable def partialTransposeLinear : Herm Q ≃ₗ[ℝ] Herm Q where
  toFun M := ⟨girardGourPartialTranspose M.1,by
    change (girardGourPartialTranspose M.1)ᴴ=girardGourPartialTranspose M.1
    ext ⟨i,j⟩ ⟨k,l⟩
    have h := congrFun (congrFun M.property (i,l)) (k,j)
    simpa [girardGourPartialTranspose,Matrix.conjTranspose_apply] using h⟩
  invFun M := ⟨girardGourPartialTranspose M.1,by
    change (girardGourPartialTranspose M.1)ᴴ=girardGourPartialTranspose M.1
    ext ⟨i,j⟩ ⟨k,l⟩
    have h := congrFun (congrFun M.property (i,l)) (k,j)
    simpa [girardGourPartialTranspose,Matrix.conjTranspose_apply] using h⟩
  left_inv M := by apply Subtype.ext; ext ⟨i,j⟩ ⟨k,l⟩; rfl
  right_inv M := by apply Subtype.ext; ext ⟨i,j⟩ ⟨k,l⟩; rfl
  map_add' X Y := by apply Subtype.ext; ext ⟨i,j⟩ ⟨k,l⟩; rfl
  map_smul' r X := by apply Subtype.ext; ext ⟨i,j⟩ ⟨k,l⟩; rfl

noncomputable def traceLinear : Herm Q →ₗ[ℝ] ℝ where
  toFun M := M.1.trace.re
  map_add' X Y := by change (X.1+Y.1).trace.re=X.1.trace.re+Y.1.trace.re; rw [Matrix.trace_add,Complex.add_re]
  map_smul' r X := by change (r • X.1).trace.re=r*X.1.trace.re; rw [Matrix.trace_smul]; simp [Complex.real_smul]

lemma hermFinite : Module.Finite ℝ (Herm Q) := by
  change Module.Finite ℝ (selfAdjoint.submodule ℝ (Matrix Q Q ℂ)); infer_instance

lemma herm_trace_zero_member (M : Herm Q) (h : traceLinear M=0) : M.1.trace=0 := by
  apply Complex.ext
  · exact h
  · have he : star M.1.trace=M.1.trace := by
      rw [←Matrix.trace_conjTranspose]
      exact congrArg Matrix.trace M.property
    have hi := congrArg Complex.im he
    simp at hi
    simp
    linarith

lemma intersect_nonzero (S T : Submodule ℝ (Herm Q))
    (hS : 9 ≤ Module.finrank ℝ S) (hT : 9 ≤ Module.finrank ℝ T) :
    ∃ M : Herm Q, M≠0 ∧ M∈S ∧ M∈T ∧ M.1.trace=0 := by
  letI := hermFinite
  let P := S⊓T
  have hdim := herm_finrank Q
  norm_num [Fintype.card_prod, pow_two] at hdim
  have hST := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hL : Module.finrank ℝ (↥(S⊔T)) ≤ Module.finrank ℝ (Herm Q) := Submodule.finrank_le _
  have hP : 2 ≤ Module.finrank ℝ P := by dsimp [P]; omega
  let f : P →ₗ[ℝ] ℝ := traceLinear.comp P.subtype
  have hF := LinearMap.finrank_range_add_finrank_ker f
  have hRange : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by simpa using Submodule.finrank_le (LinearMap.range f)
  have hk : 0<Module.finrank ℝ (LinearMap.ker f) := by omega
  have hne : LinearMap.ker f ≠ ⊥ := by intro h; rw [h,finrank_bot] at hk; omega
  obtain ⟨X,hX,hneq⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨X.1,fun h => hneq (Subtype.ext h),X.2.1,X.2.2,?_⟩
  exact herm_trace_zero_member X.1 (LinearMap.mem_ker.mp hX)

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma scalar_perturbation (X : Herm ι) (δ : ℝ) (hδ : 0<δ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, |t|  ≤  ε → (((δ:ℂ) • 1+t • X.1):Matrix ι ι ℂ).PosSemidef := by
  let hX : X.1.IsHermitian := X.property
  let M : ℝ := 1+∑ i, |hX.eigenvalues i|
  have hM : 0<M := by dsimp [M]; positivity
  have hm (i : ι) : |hX.eigenvalues i|  ≤  M := by
    have h : |hX.eigenvalues i|  ≤  ∑ j,|hX.eigenvalues j| :=
      Finset.single_le_sum (f:=fun j=>|hX.eigenvalues j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)
    dsimp [M]; linarith
  refine ⟨δ/M,by positivity,?_⟩
  intro t ht
  have heig (i : ι) : 0 ≤ δ+t*hX.eigenvalues i := by
    have h1 := mul_le_mul ht (hm i) (abs_nonneg _) (by positivity : 0  ≤  δ/M)
    have h2 : δ/M*M=δ := by field_simp
    rw [h2,←abs_mul] at h1
    have := (abs_le.mp h1).1
    linarith
  let U := hX.eigenvectorUnitary
  have hU : (U:Matrix ι ι ℂ)* (U:Matrix ι ι ℂ)ᴴ=1 := Unitary.coe_mul_star_self U
  have hδU : (U:Matrix ι ι ℂ)*((δ:ℂ) • 1)*(U:Matrix ι ι ℂ)ᴴ=(δ:ℂ) • 1 := by
    rw [mul_smul_comm,smul_mul_assoc,Matrix.mul_one,hU]
  have hE : (δ:ℂ) • 1+t • X.1=(U:Matrix ι ι ℂ)*diagonal (fun i=>((δ+t*hX.eigenvalues i:ℝ):ℂ))*(U:Matrix ι ι ℂ)ᴴ := by
    have hD : diagonal (fun i=>((δ+t*hX.eigenvalues i:ℝ):ℂ))=(δ:ℂ) • 1+t • diagonal (fun i=>(hX.eigenvalues i:ℂ)) := by
      ext i j
      by_cases h:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h,Complex.real_smul]
    have hspec := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    rw [hD,Matrix.mul_add,Matrix.add_mul,hδU,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (fun Z : Matrix ι ι ℂ => (δ:ℂ) • 1+t • Z) hspec
  rw [hE]
  exact (Matrix.posSemidef_diagonal_iff.mpr (fun i=>Complex.zero_le_real.mpr (heig i))).mul_mul_conjTranspose_same _

lemma diagonal_perturbation (eig : ι → ℝ) (heig : ∀ i,0<eig i) (X : Herm ι) :
    ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, |t| ≤ ε → (diagonal (fun i=>(eig i:ℂ))+t • X.1).PosSemidef := by
  classical
  have hdelta : ∃ δ : ℝ, 0<δ ∧ ∀ i,δ ≤ eig i := by
    by_cases h : Nonempty ι
    · letI := h
      obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ eig Finset.univ_nonempty
      exact ⟨eig i,heig i,fun j=>hi j (Finset.mem_univ j)⟩
    · exact ⟨1,by norm_num,fun i=>(h ⟨i⟩).elim⟩
  obtain ⟨δ,hδ,hδeig⟩ := hdelta
  obtain ⟨ε,hε,he⟩ := scalar_perturbation X δ hδ
  refine ⟨ε,hε,fun t ht=>?_⟩
  have hD : diagonal (fun i=>(eig i:ℂ))=diagonal (fun i=>((eig i-δ:ℝ):ℂ))+(δ:ℂ) • 1 := by
    ext i j
    by_cases h:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  rw [hD,add_assoc]
  exact (Matrix.posSemidef_diagonal_iff.mpr (fun i=>Complex.zero_le_real.mpr (sub_nonneg.mpr (hδeig i)))).add (he t ht)

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def positiveSupport (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : Finset ι :=
  Finset.univ.filter (fun i=>0<hA.isHermitian.eigenvalues i)

lemma support_positive (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (i : positiveSupport A hA) : 0<hA.isHermitian.eigenvalues i.1 :=
  (Finset.mem_filter.mp i.2).2

noncomputable def supportBasis (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : Matrix ι (positiveSupport A hA) ℂ :=
  (hA.isHermitian.eigenvectorUnitary:Matrix ι ι ℂ)*coordInclusion (positiveSupport A hA)

lemma basisIsometry (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : (supportBasis A hA)ᴴ*supportBasis A hA=1 := by
  have hU : (hA.isHermitian.eigenvectorUnitary:Matrix ι ι ℂ)ᴴ*(hA.isHermitian.eigenvectorUnitary:Matrix ι ι ℂ)=1 :=
    Unitary.coe_star_mul_self _
  unfold supportBasis
  rw [Matrix.conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (coordInclusion _ )ᴴ,hU,Matrix.mul_one,coordIsometry]

lemma diagSupport (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    coordInclusion (positiveSupport A hA)*diagonal (fun i : positiveSupport A hA => (hA.isHermitian.eigenvalues i.1:ℂ))*(coordInclusion (positiveSupport A hA))ᴴ =
    diagonal (fun i => (hA.isHermitian.eigenvalues i:ℂ)) := by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,coordInclusion,diagonal_apply]
  by_cases hij:i=j
  · subst j
    by_cases hi: i∈positiveSupport A hA
    · let x : positiveSupport A hA := ⟨i,hi⟩
      rw [Finset.sum_eq_single x]
      · simp [x]
      · intro b _ hb
        have he : i≠b.1 := fun h => hb (Subtype.ext h.symm)
        simp [he]
      · simp
    · have hzero : hA.isHermitian.eigenvalues i=0 := by
        unfold positiveSupport at hi
        simp at hi
        exact le_antisymm hi (hA.eigenvalues_nonneg i)
      rw [hzero,Complex.ofReal_zero,ite_self]
      apply Finset.sum_eq_zero
      intro b _
      have h : i≠b.1 := fun he => hi (he.symm ▸ b.2)
      simp [h]
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hi:i=b.1
    · have hj:j≠b.1 := fun h=>hij (hi.trans h.symm)
      simp [hi,hj]
    · simp [hi]

lemma spectralSupport (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : A=supportBasis A hA*
    diagonal (fun i : positiveSupport A hA => (hA.isHermitian.eigenvalues i.1:ℂ))*(supportBasis A hA)ᴴ := by
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  unfold supportBasis
  rw [Matrix.conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (hA.isHermitian.eigenvectorUnitary:Matrix ι ι ℂ),Matrix.mul_assoc (hA.isHermitian.eigenvectorUnitary:Matrix ι ι ℂ),diagSupport]
  exact hspec

noncomputable def perturbationSpace (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : Submodule ℝ (Herm ι) :=
  LinearMap.range (compressInto (supportBasis A hA))

lemma perturbationDimension (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    Module.finrank ℝ (perturbationSpace A hA)=(positiveSupport A hA).card^2 := by
  unfold perturbationSpace
  rw [compressInto_rank _ (basisIsometry A hA),Fintype.card_coe]

lemma perturbation_preserves (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (X : Herm ι) (hx : X∈perturbationSpace A hA) :
    ∃ ε : ℝ,0<ε ∧ ∀ t : ℝ,|t|  ≤  ε → (A+t • X.1).PosSemidef := by
  obtain ⟨Y,hY⟩ := hx
  obtain ⟨ε,hε,he⟩ := diagonal_perturbation (fun i : positiveSupport A hA=> hA.isHermitian.eigenvalues i.1) (support_positive A hA) Y
  refine ⟨ε,hε,fun t ht=>?_⟩
  have hX : X.1=supportBasis A hA*Y.1*(supportBasis A hA)ᴴ := (congrArg Subtype.val hY).symm
  let W := supportBasis A hA
  let D := diagonal (fun i : positiveSupport A hA=>(hA.isHermitian.eigenvalues i.1:ℂ))
  have h : A+t • X.1=W*(D+t • Y.1)*Wᴴ := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg₂ (·+·) (spectralSupport A hA) (congrArg (t • ·) hX)
  rw [h]
  exact (he t ht).mul_mul_conjTranspose_same W

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma zero_det_product (w : Q → ℂ) (h : w (0,0)*w (1,1)=w (0,1)*w (1,0)) :
    ∃ a b : Fin 2 → ℂ, w=(fun p=>a p.1*b p.2) := by
  by_cases h00 : w (0,0)=0
  · by_cases h01 : w (0,1)=0
    · refine ⟨![0,1],![w (1,0),w (1,1)],?_⟩
      funext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [h00,h01]
    · have h10 : w (1,0)=0 := by
        rw [h00,zero_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left h01
      refine ⟨![w (0,1),w (1,1)],![0,1],?_⟩
      funext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [h00,h10]
  · refine ⟨![w (0,0),w (1,0)],![1,w (0,1)/w (0,0)],?_⟩
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp
      linear_combination h

/-- The determinant-pencil argument follows the two-qubit fixed-negativity proof at the TrureTuring revision 319003fd4fb142c40fd66dcc33ac1295944461b1. -/
theorem product_nonnegative
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : σ.PosSemidef)
    (a b : Fin 2 → ℂ) :
    0 ≤ (star (fun p : Fin 2 × Fin 2 => a p.1 * b p.2) ⬝ᵥ
      (girardGourPartialTranspose σ *ᵥ (fun p => a p.1 * b p.2))).re := by
  have heq : star (fun p : Fin 2 × Fin 2 => a p.1 * b p.2) ⬝ᵥ
      (girardGourPartialTranspose σ *ᵥ (fun p => a p.1 * b p.2)) =
      star (fun p : Fin 2 × Fin 2 => a p.1 * star (b p.2)) ⬝ᵥ
        (σ *ᵥ (fun p => a p.1 * star (b p.2))) := by
    simp [girardGourPartialTranspose, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    ring
  rw [heq]
  exact hσ.re_dotProduct_nonneg _

/-- A complex determinant pencil supplies a product vector in any two-vector span. -/
theorem product_in_span (v w : Fin 2 × Fin 2 → ℂ) (hw : w ≠ 0)
    (hv : ∀ t : ℂ, v + t • w ≠ 0) :
    ∃ (a b : Fin 2 → ℂ), (fun p : Fin 2 × Fin 2 => a p.1 * b p.2) ≠ 0 ∧
      ((fun p : Fin 2 × Fin 2 => a p.1 * b p.2) = w ∨
        ∃ t : ℂ, (fun p : Fin 2 × Fin 2 => a p.1 * b p.2) = v + t • w) := by
  by_cases hd : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) = 0
  · obtain ⟨a, b, hab⟩ :=
      zero_det_product w (sub_eq_zero.mp hd)
    have heq : w = fun p => a p.1 * b p.2 := hab
    exact ⟨a, b, heq ▸ hw, Or.inl heq.symm⟩
  · let p : Polynomial ℂ :=
      Polynomial.C (w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0)) * Polynomial.X ^ 2 +
      Polynomial.C (v (0, 0) * w (1, 1) + w (0, 0) * v (1, 1) -
        v (0, 1) * w (1, 0) - w (0, 1) * v (1, 0)) * Polynomial.X +
      Polynomial.C (v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0))
    have hp : p.degree ≠ 0 := by
      rw [Polynomial.degree_quadratic hd]
      norm_num
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hp
    have hsing : (v + t • w) (0, 0) * (v + t • w) (1, 1) -
        (v + t • w) (0, 1) * (v + t • w) (1, 0) = 0 := by
      have hroot : p.eval t = 0 := ht
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hroot
      change (v (0, 0) + t * w (0, 0)) * (v (1, 1) + t * w (1, 1)) -
        (v (0, 1) + t * w (0, 1)) * (v (1, 0) + t * w (1, 0)) = 0
      linear_combination hroot
    obtain ⟨a, b, hab⟩ :=
      zero_det_product (v + t • w) (sub_eq_zero.mp hsing)
    have heq : v + t • w = fun p => a p.1 * b p.2 := hab
    exact ⟨a, b, heq ▸ hv t, Or.inr ⟨t, heq.symm⟩⟩

/-- Two distinct orthonormal eigenvectors cannot both have negative eigenvalues. -/
theorem negative_eigenvalue_unique
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : σ.PosSemidef)
    (hA : (girardGourPartialTranspose σ).IsHermitian) (i j : Fin 2 × Fin 2)
    (hi : hA.eigenvalues i < 0) (hj : hA.eigenvalues j < 0) : i = j := by
  by_contra hij
  let v : Fin 2 × Fin 2 → ℂ := hA.eigenvectorBasis i
  let w : Fin 2 × Fin 2 → ℂ := hA.eigenvectorBasis j
  have hinner (k l : Fin 2 × Fin 2) :
      star (hA.eigenvectorBasis k : Fin 2 × Fin 2 → ℂ) ⬝ᵥ
        (hA.eigenvectorBasis l : Fin 2 × Fin 2 → ℂ) = if k = l then 1 else 0 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal k l
  have hvv : star v ⬝ᵥ v = 1 := by simpa [v] using hinner i i
  have hww : star w ⬝ᵥ w = 1 := by simpa [w] using hinner j j
  have hvw : star v ⬝ᵥ w = 0 := by simpa [v, w, hij] using hinner i j
  have hwv : star w ⬝ᵥ v = 0 := by simpa [v, w, Ne.symm hij] using hinner j i
  have hw : w ≠ 0 := by intro hz; simp [hz] at hww
  have hv (t : ℂ) : v + t • w ≠ 0 := by
    intro hz
    have ht := congrArg (fun z => star v ⬝ᵥ z) hz
    simp [dotProduct_add, dotProduct_smul, hvv, hvw] at ht
  obtain ⟨a, b, hab, hspan⟩ := product_in_span v w hw hv
  have hnonneg := product_nonnegative σ hσ a b
  rcases hspan with heq | ⟨t, heq⟩
  · rw [heq] at hnonneg
    have heig : girardGourPartialTranspose σ *ᵥ w = (hA.eigenvalues j : ℂ) • w := by
      funext k
      simpa [w, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using
        congrFun (hA.mulVec_eigenvectorBasis j) k
    rw [heig, dotProduct_smul, hww] at hnonneg
    exact (not_le_of_gt hj) (by simpa [smul_eq_mul] using hnonneg)
  · rw [heq] at hnonneg
    have heigv : girardGourPartialTranspose σ *ᵥ v = (hA.eigenvalues i : ℂ) • v := by
      funext k
      simpa [v, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using
        congrFun (hA.mulVec_eigenvectorBasis i) k
    have heigw : girardGourPartialTranspose σ *ᵥ w = (hA.eigenvalues j : ℂ) • w := by
      funext k
      simpa [w, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using
        congrFun (hA.mulVec_eigenvectorBasis j) k
    have hform : star (v + t • w) ⬝ᵥ (girardGourPartialTranspose σ *ᵥ (v + t • w)) =
        (hA.eigenvalues i : ℂ) + (hA.eigenvalues j : ℂ) * (star t * t) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, heigv, heigw]
      simp [star_add, star_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, hvv, hww, hvw, hwv, smul_eq_mul]
      ring
    have hstar : star t * t = (Complex.normSq t : ℂ) := by
      exact (Complex.normSq_eq_conj_mul_self (z := t)).symm
    rw [hform, hstar] at hnonneg
    simp [Complex.mul_re] at hnonneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hj.le (Complex.normSq_nonneg t)]


end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma null_shift_unique (σ : GirardGourTwoQubitMatrix) (hσ : σ.PosSemidef) (t : ℝ) (ht : 0<t)
    (hA : (girardGourPartialTranspose σ+(t:ℂ) • 1).PosSemidef) (i j : Q)
    (hi : hA.isHermitian.eigenvalues i=0) (hj : hA.isHermitian.eigenvalues j=0) : i=j := by
  by_contra hij
  let v : Q → ℂ := hA.isHermitian.eigenvectorBasis i
  let w : Q → ℂ := hA.isHermitian.eigenvectorBasis j
  have hinner (k l : Q) : star (hA.isHermitian.eigenvectorBasis k : Q → ℂ) ⬝ᵥ (hA.isHermitian.eigenvectorBasis l : Q → ℂ) = if k=l then 1 else 0 := by
    rw [dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp hA.isHermitian.eigenvectorBasis.orthonormal k l
  have hvv : star v ⬝ᵥ v=1 := by simpa [v] using hinner i i
  have hww : star w ⬝ᵥ w=1 := by simpa [w] using hinner j j
  have hvw : star v ⬝ᵥ w=0 := by simpa [v,w,hij] using hinner i j
  have hw : w≠0 := by intro hz; simp [hz] at hww
  have hv (z : ℂ) : v+z • w≠0 := by
    intro h; have hh := congrArg (fun x=>star v ⬝ᵥ x) h
    simp [dotProduct_add,dotProduct_smul,hvv,hvw] at hh
  let A := girardGourPartialTranspose σ+(t:ℂ) • 1
  have hnull (k : Q) (hk : hA.isHermitian.eigenvalues k=0) : A*ᵥ(hA.isHermitian.eigenvectorBasis k : Q → ℂ)=0 := by
    funext x
    simpa [A,hk,Pi.smul_apply,Complex.real_smul,smul_eq_mul] using congrFun (hA.isHermitian.mulVec_eigenvectorBasis k) x
  obtain ⟨a,b,hne,hspan⟩ := product_in_span v w hw hv
  let e : Q → ℂ := fun p=>a p.1*b p.2
  have he0 : A*ᵥe=0 := by
    rcases hspan with h|⟨z,h⟩
    · rw [show e=w from h]; exact hnull j hj
    · rw [show e=v+z • w from h,Matrix.mulVec_add,Matrix.mulVec_smul,hnull i hi,hnull j hj]
      simp
  have hn : 0  ≤  (star e ⬝ᵥ (girardGourPartialTranspose σ*ᵥe)).re := product_nonnegative σ hσ a b
  have hne' : e≠0 := hne
  have hpos : 0<∑ k,‖e k‖^2 := by
    apply Finset.sum_pos'
    · intro k _; positivity
    · obtain ⟨k,hk⟩ : ∃ k,e k≠0 := by by_contra! h; exact hne' (funext h)
      exact ⟨k,Finset.mem_univ _,by positivity⟩
  have hf : (star e ⬝ᵥ e).re=∑ k,‖e k‖^2 := by
    simp [dotProduct,Complex.re_sum,Pi.star_apply,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]
  have H := congrArg (fun x=> (star e ⬝ᵥ x).re) he0
  simp only [A,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,dotProduct_smul,Complex.add_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,dotProduct_zero,Complex.zero_re,hf] at H
  nlinarith [mul_pos ht hpos]

lemma shifted_support_three (σ : GirardGourTwoQubitMatrix) (hσ : σ.PosSemidef) (t : ℝ) (ht : 0<t)
    (hA : (girardGourPartialTranspose σ+(t:ℂ) • 1).PosSemidef) :
    3 ≤ (positiveSupport (girardGourPartialTranspose σ+(t:ℂ) • 1) hA).card := by
  classical
  let A := girardGourPartialTranspose σ+(t:ℂ) • 1
  let S := positiveSupport A hA
  have hcard : (Sᶜ : Finset Q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hz (k : Q) (hk : k∈Sᶜ) : hA.isHermitian.eigenvalues k=0 := by
      have hn : k∉S := Finset.mem_compl.mp hk
      unfold S positiveSupport at hn
      simp at hn
      exact le_antisymm hn (hA.eigenvalues_nonneg k)
    exact null_shift_unique σ hσ t ht hA i j (hz i hi) (hz j hj)
  have htotal : (Sᶜ : Finset Q).card+S.card=4 := by
    rw [Finset.card_compl_add_card]
    decide
  change 3 ≤ S.card
  omega

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

def admissible (t : ℝ) : Set (Herm Q) := {X | X.1.PosSemidef ∧ X.1.trace=1 ∧ (girardGourPartialTranspose X.1+(t:ℂ) • 1).PosSemidef}

lemma extreme_rank_le_two (t : ℝ) (ht : 0<t) (X : Herm Q) (hx : X∈(admissible t).extremePoints ℝ) :
    (positiveSupport X.1 hx.1.1).card  ≤  2 := by
  classical
  letI := hermFinite
  have hX := hx.1.1
  have htrace := hx.1.2.1
  have hA := hx.1.2.2
  let A := girardGourPartialTranspose X.1+(t:ℂ) • 1
  let S := perturbationSpace X.1 hX
  let T := (perturbationSpace A hA).map partialTransposeLinear.symm.toLinearMap
  have hT : 9 ≤ Module.finrank ℝ T := by
    have hmap : Module.finrank ℝ T=Module.finrank ℝ (perturbationSpace A hA) := by
      exact (Submodule.equivMapOfInjective partialTransposeLinear.symm.toLinearMap partialTransposeLinear.symm.injective (perturbationSpace A hA)).finrank_eq.symm
    rw [hmap,perturbationDimension]
    have hn := shifted_support_three X.1 hX t ht hA
    exact Nat.pow_le_pow_left hn 2
  by_contra! hcard
  have hS : 9 ≤ Module.finrank ℝ S := by
    dsimp [S]; rw [perturbationDimension]
    exact Nat.pow_le_pow_left (by omega : 3 ≤ (positiveSupport X.1 hX).card) 2
  obtain ⟨M,hM,hMS,hMT,htr⟩ := intersect_nonzero S T hS hT
  have hPT : partialTransposeLinear M∈perturbationSpace A hA := by
    obtain ⟨Y,hY,hEq⟩ := hMT
    have he : partialTransposeLinear M=Y := by rw [←hEq]; exact partialTransposeLinear.apply_symm_apply Y
    rwa [he]
  obtain ⟨ε,hε,h1⟩ := perturbation_preserves X.1 hX M hMS
  obtain ⟨δ,hδ,h2⟩ := perturbation_preserves A hA (partialTransposeLinear M) hPT
  let r := min ε δ
  have hr : 0<r := lt_min hε hδ
  have hre : r ≤ ε := min_le_left _ _
  have hrd : r ≤ δ := min_le_right _ _
  have hplus : X+r • M∈admissible t := by
    change (X.1+r • M.1).PosSemidef ∧ (X.1+r • M.1).trace=1 ∧ (girardGourPartialTranspose (X.1+r • M.1)+(t:ℂ) • 1).PosSemidef
    refine ⟨h1 r (by rwa [abs_of_pos hr]),?_,?_⟩
    · rw [Matrix.trace_add,Matrix.trace_smul,htrace,htr,smul_zero,add_zero]
    · have hP : girardGourPartialTranspose (X.1+r • M.1)=girardGourPartialTranspose X.1+r • (partialTransposeLinear M).1 := by
        exact congrArg Subtype.val (by simp : partialTransposeLinear (X+r • M)=partialTransposeLinear X+r • partialTransposeLinear M)
      rw [hP,add_right_comm]
      exact h2 r (by rwa [abs_of_pos hr])
  have hminus : X+(-r) • M∈admissible t := by
    change (X.1+(-r) • M.1).PosSemidef ∧ (X.1+(-r) • M.1).trace=1 ∧ (girardGourPartialTranspose (X.1+(-r) • M.1)+(t:ℂ) • 1).PosSemidef
    refine ⟨h1 (-r) (by simpa [abs_of_pos hr] using hre),?_,?_⟩
    · rw [Matrix.trace_add,Matrix.trace_smul,htrace,htr,smul_zero,add_zero]
    · have hP : girardGourPartialTranspose (X.1+(-r) • M.1)=girardGourPartialTranspose X.1+(-r) • (partialTransposeLinear M).1 := by
        exact congrArg Subtype.val (by simp : partialTransposeLinear (X+(-r) • M)=partialTransposeLinear X+(-r) • partialTransposeLinear M)
      rw [hP,add_right_comm]
      exact h2 (-r) (by simpa [abs_of_pos hr] using hrd)
  have hmid : X∈openSegment ℝ (X+r • M) (X+(-r) • M) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  have heq := hx.2 hplus hminus hmid
  have hm : r • M=0 := by
    have h := heq
    change X+r • M=X at h
    exact add_eq_left.mp h
  exact hM ((smul_eq_zero.mp hm).resolve_left hr.ne')

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Module.Finite ℝ E]

noncomputable def combinations (s : Set E) (m : ℕ) : Set E :=
  (fun p : (Fin m → ℝ) × (Fin m → E) => ∑ i,p.1 i • p.2 i) '' (stdSimplex ℝ (Fin m) ×ˢ Set.pi Set.univ (fun _=>s))

lemma combinations_compact (s : Set E) (hs : IsCompact s) (m : ℕ) : IsCompact (combinations s m) := by
  unfold combinations
  apply IsCompact.image
  · exact (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi fun _=>hs)
  · fun_prop

lemma compact_convex_hull (s : Set E) (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let n := Module.finrank ℝ E+1
  have he : convexHull ℝ s = ⋃ i : Fin (n+1),combinations s i.val := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨I,hI,z,w,hz,ha,hw,hws,hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      letI := hI
      let m := Fintype.card I
      have hdim : m ≤ n := by
        dsimp [m,n]
        exact ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := Fintype.equivFin I
      apply Set.mem_iUnion.mpr
      refine ⟨⟨m,by omega⟩,?_⟩
      unfold combinations
      refine ⟨(w ∘ e.symm,z ∘ e.symm),⟨?_,?_⟩,?_⟩
      · refine ⟨fun i=>(hw _).le,?_⟩
        exact (Equiv.sum_comp e.symm w).trans hws
      · intro i _
        exact hz ⟨_,rfl⟩
      · exact (Equiv.sum_comp e.symm (fun i=>w i • z i)).trans hsum
    · intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩ := hi
      exact (convex_convexHull ℝ s).sum_mem (fun j _=>hw.1 j) hw.2 (fun j _=>subset_convexHull ℝ s (hz j (Set.mem_univ j)))
  rw [he]
  exact isCompact_iUnion (fun i=>combinations_compact s hs i.val)

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.Elementwise
namespace BinegativityStudy

lemma entry_le_one (A : GirardGourTwoQubitMatrix) (hA : A.PosSemidef) (htr : A.trace=1) (i j : Q) : ‖A i j‖  ≤  1 := by
  let h := hA.isHermitian
  let U := h.eigenvectorUnitary
  have hnorm (k : Q) : ∑ x : Q, ‖(U:Matrix Q Q ℂ) x k‖^2=1 := by
    change ∑ x : Q, ‖(U:Matrix Q Q ℂ) x k‖^2=1
    simp only [U,Matrix.IsHermitian.eigenvectorUnitary_apply]
    have hn := h.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at hn
    have hh := congrArg (fun x : ℝ => x^2) hn
    rw [Real.sq_sqrt (by positivity)] at hh
    simpa using hh
  have hu (i k : Q) : ‖(U:Matrix Q Q ℂ) i k‖ ≤ 1 := by
    have h1 : ‖(U:Matrix Q Q ℂ) i k‖^2  ≤  ∑ x,‖(U:Matrix Q Q ℂ) x k‖^2 :=
      Finset.single_le_sum (f:=fun x=>‖(U:Matrix Q Q ℂ) x k‖^2) (fun x _=>sq_nonneg _) (Finset.mem_univ i)
    rw [hnorm] at h1
    nlinarith [norm_nonneg ((U:Matrix Q Q ℂ) i k)]
  have hsum : ∑ k : Q,h.eigenvalues k=1 := by
    have he := h.trace_eq_sum_eigenvalues
    rw [htr] at he
    have hr := congrArg Complex.re he
    simpa [Complex.re_sum] using hr.symm
  have he : A i j = ∑ k : Q,(U:Matrix Q Q ℂ) i k * (h.eigenvalues k:ℂ) * star ((U:Matrix Q Q ℂ) j k) := by
    have hs := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hs2 := congrArg (fun M : Matrix Q Q ℂ=>M i j) hs
    change A i j = ((U:Matrix Q Q ℂ)*diagonal (fun k=>(h.eigenvalues k:ℂ))*(U:Matrix Q Q ℂ)ᴴ) i j at hs2
    rw [Matrix.mul_apply] at hs2
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply] at hs2
    exact hs2
  rw [he]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA.eigenvalues_nonneg _)]
  calc
    _  ≤  ∑ k : Q,h.eigenvalues k := by
      apply Finset.sum_le_sum
      intro k _
      have hnn := hA.eigenvalues_nonneg k
      calc
        _  ≤  1*h.eigenvalues k * ‖(U:Matrix Q Q ℂ) j k‖ := by gcongr; exact hu i k
        _  ≤  1*h.eigenvalues k*1 := by gcongr; exact hu j k
        _ = _ := by ring
    _ = 1 := hsum

lemma continuous_pt : Continuous (girardGourPartialTranspose : GirardGourTwoQubitMatrix → GirardGourTwoQubitMatrix) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun A : GirardGourTwoQubitMatrix => A (i.1,j.2) (j.1,i.2))
  fun_prop

lemma admissible_closed (t : ℝ) : IsClosed (admissible t) := by
  have h1 : IsClosed {X : Herm Q | X.1.PosSemidef} := Matrix.posSemidef_is_closed.preimage continuous_subtype_val
  have h2 : IsClosed {X : Herm Q | X.1.trace=1} := isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {X : Herm Q | (girardGourPartialTranspose X.1+(t:ℂ) • 1).PosSemidef} :=
    Matrix.posSemidef_is_closed.preimage ((continuous_pt.comp continuous_subtype_val).add continuous_const)
  exact h1.inter (h2.inter h3)

lemma admissible_compact (t : ℝ) : IsCompact (admissible t) := by
  letI : Module.Finite ℝ (Herm Q) := hermFinite
  have hb : admissible t ⊆ Metric.closedBall (0:Herm Q) 1 := by
    intro X hx
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖(X:Matrix Q Q ℂ)‖  ≤  1
    rw [Matrix.norm_le_iff (by norm_num)]
    exact fun i j=>entry_le_one X.1 hx.1 hx.2.1 i j
  exact (isCompact_closedBall (0:Herm Q) 1).of_isClosed_subset (admissible_closed t) hb

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.Elementwise
namespace BinegativityStudy

lemma admissible_convex (t : ℝ) : Convex ℝ (admissible t) := by
  intro X hX Y hY r s hr hs hrs
  have h1 : (r • X.1+s • Y.1).PosSemidef := by
    exact (hX.1.smul hr).add (hY.1.smul hs)
  have h2 : (r • X.1+s • Y.1).trace=1 := by
    rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,hX.2.1,hY.2.1]
    simp [Complex.real_smul,←Complex.ofReal_add,hrs]
  have h3 : girardGourPartialTranspose (r • X.1+s • Y.1) =
      r • girardGourPartialTranspose X.1+s • girardGourPartialTranspose Y.1 := by
    exact congrArg Subtype.val (by simp : partialTransposeLinear (r • X+s • Y)=r • partialTransposeLinear X+s • partialTransposeLinear Y)
  have h4 : girardGourPartialTranspose (r • X.1+s • Y.1)+(t:ℂ) • 1 =
      r • (girardGourPartialTranspose X.1+(t:ℂ) • 1)+s • (girardGourPartialTranspose Y.1+(t:ℂ) • 1) := by
    rw [h3,smul_add,smul_add,add_add_add_comm,←add_smul,hrs,one_smul]
  change (r • X.1+s • Y.1).PosSemidef ∧ (r • X.1+s • Y.1).trace=1 ∧ (girardGourPartialTranspose (r • X.1+s • Y.1)+(t:ℂ) • 1).PosSemidef
  refine ⟨h1,h2,?_⟩
  rw [h4]
  exact (hX.2.2.smul hr).add (hY.2.2.smul hs)

lemma cover_admissible (t : ℝ) (C : Set (Herm Q)) (hC : IsClosed C) (hconv : Convex ℝ C)
    (hx : (admissible t).extremePoints ℝ ⊆ C) : admissible t ⊆ C := by
  letI : ContinuousSMul ℝ (Herm Q) := by
    change ContinuousSMul ℝ (selfAdjoint.submodule ℝ (Matrix Q Q ℂ))
    infer_instance
  letI : LocallyConvexSpace ℝ (Matrix Q Q ℂ) := by
    change LocallyConvexSpace ℝ (Q → Q → ℂ)
    infer_instance
  letI : LocallyConvexSpace ℝ (Herm Q) := by
    change LocallyConvexSpace ℝ (selfAdjoint.submodule ℝ (Matrix Q Q ℂ))
    infer_instance
  have hA := closure_convexHull_extremePoints (admissible_compact t) (admissible_convex t)
  rw [←hA]
  exact closure_minimal (convexHull_min hx hconv) hC

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.Elementwise
namespace BinegativityStudy

noncomputable def pureHerm (v : Q → ℂ) : Herm Q := ⟨vecMulVec v (star v),(Matrix.posSemidef_vecMulVec_self_star v).isHermitian⟩

def unitWords : Set (Q → ℂ) := {v | ∑ i,‖v i‖^2=1}

lemma unitWords_compact : IsCompact unitWords := by
  have hclosed : IsClosed unitWords := isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_closedBall (0:Q → ℂ) 1).of_isClosed_subset hclosed
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have h : ‖v i‖^2  ≤  ∑ j,‖v j‖^2 := Finset.single_le_sum (f:=fun j=>‖v j‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  change ∑ j,‖v j‖^2=1 at hv
  rw [hv] at h
  nlinarith [norm_nonneg (v i)]

lemma pureHerm_continuous : Continuous pureHerm := by
  apply Continuous.subtype_mk
  fun_prop

noncomputable def pureGraph : Set (Herm Q × ℝ) :=
  (fun v => (pureHerm v,girardGourPureConcurrence v)) '' unitWords

lemma pureGraph_compact : IsCompact pureGraph := by
  apply unitWords_compact.image
  exact pureHerm_continuous.prodMk (by unfold girardGourPureConcurrence; fun_prop)

noncomputable def belowRoof (c : ℝ) : Set (Herm Q) := Prod.fst '' (convexHull ℝ pureGraph ∩ {p | p.2 ≤ c})

lemma roof_closed (c : ℝ) : IsClosed (belowRoof c) := by
  letI : Module.Finite ℝ (Herm Q) := hermFinite
  letI : ContinuousSMul ℝ (Herm Q) := by change ContinuousSMul ℝ (selfAdjoint.submodule ℝ (Matrix Q Q ℂ)); infer_instance
  have hc := compact_convex_hull pureGraph pureGraph_compact
  exact ((hc.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst).isClosed

lemma roof_convex (c : ℝ) : Convex ℝ (belowRoof c) := by
  unfold belowRoof
  have h : Convex ℝ {p : Herm Q × ℝ | p.2 ≤ c} := by
    intro x hx y hy a b ha hb hab
    change a*x.2+b*y.2≤c
    calc
      _ ≤ a*c+b*c := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = c := by rw [←add_mul,hab,one_mul]
  exact ((convex_convexHull ℝ pureGraph).inter h).linear_image (LinearMap.fst ℝ (Herm Q) ℝ)

lemma roof_mem_of_ensemble (c : ℝ) (X : Herm Q) (k : ℕ) (p : Fin k → ℝ) (v : Fin k → Q → ℂ)
    (hp : ∀ i,0 ≤ p i) (hps : ∑ i,p i=1) (hv : ∀ i,v i∈unitWords)
    (hX : X.1=∑ i,(p i:ℂ) • vecMulVec (v i) (star (v i)))
    (hc : ∑ i,p i*girardGourPureConcurrence (v i) ≤ c) : X∈belowRoof c := by
  refine ⟨(X,∑ i,p i*girardGourPureConcurrence (v i)),⟨?_,hc⟩,rfl⟩
  have he : ∑ i, p i • (pureHerm (v i),girardGourPureConcurrence (v i))=(X,∑ i,p i*girardGourPureConcurrence (v i)) := by
    apply Prod.ext
    · change (LinearMap.fst ℝ (Herm Q) ℝ) (∑ i, p i • (pureHerm (v i),girardGourPureConcurrence (v i))) = X
      rw [map_sum]
      apply Subtype.ext
      simpa [pureHerm,Complex.coe_smul] using hX.symm
    · change (LinearMap.snd ℝ (Herm Q) ℝ) (∑ i, p i • (pureHerm (v i),girardGourPureConcurrence (v i))) = _
      rw [map_sum]
      simp [smul_eq_mul]
  rw [←he]
  exact (convex_convexHull ℝ pureGraph).sum_mem (fun i _=>hp i) hps (fun i _=>subset_convexHull ℝ pureGraph ⟨v i,hv i,rfl⟩)

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma concurrence_nonneg (σ : GirardGourTwoQubitMatrix) : 0 ≤ girardGourConcurrence σ := by
  unfold girardGourConcurrence
  apply Real.sInf_nonneg
  rintro x ⟨k,p,v,hp,hv,hX,rfl⟩
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (by unfold girardGourPureConcurrence; positivity))

lemma roof_implies_bound (c : ℝ) (X : Herm Q) (hx : X∈belowRoof c) : girardGourConcurrence X.1 ≤ c := by
  classical
  obtain ⟨⟨Y,y⟩,⟨hy,hc⟩,hYX⟩ := hx
  change Y=X at hYX
  subst Y
  obtain ⟨I,hI,z,w,hz,ha,hw,hws,hsum⟩ := eq_pos_convex_span_of_mem_convexHull hy
  letI : Fintype I := hI
  have h (i : I) : ∃ v : Q → ℂ,v∈unitWords ∧ (pureHerm v,girardGourPureConcurrence v)=z i := hz ⟨i,rfl⟩
  choose v hv hze using h
  let e := Fintype.equivFin I
  let p := w ∘ e.symm
  let ψ := v ∘ e.symm
  have hsum' : ∑ i, p i • (pureHerm (ψ i),girardGourPureConcurrence (ψ i))=(X,y) := by
    dsimp [p,ψ]
    calc
      _ = ∑ i : I, w i • (pureHerm (v i),girardGourPureConcurrence (v i)) := Equiv.sum_comp e.symm (fun i=>w i • (pureHerm (v i),girardGourPureConcurrence (v i)))
      _ = _ := by simp_rw [hze]; exact hsum
  have hX : X.1=∑ i,(p i:ℂ) • vecMulVec (ψ i) (star (ψ i)) := by
    have he := congrArg (LinearMap.fst ℝ (Herm Q) ℝ) hsum'
    rw [map_sum] at he
    have he' := congrArg Subtype.val he
    simpa [pureHerm,Complex.coe_smul] using he'.symm
  have hy' : y=∑ i,p i*girardGourPureConcurrence (ψ i) := by
    have he := congrArg (LinearMap.snd ℝ (Herm Q) ℝ) hsum'
    rw [map_sum] at he
    simpa [smul_eq_mul] using he.symm
  apply le_trans ?_ hc
  unfold girardGourConcurrence
  apply csInf_le
  · use 0
    rintro x ⟨k,p',v',hp',hv',hX',rfl⟩
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hp' i) (by unfold girardGourPureConcurrence; positivity))
  · exact ⟨Fintype.card I,p,ψ,fun i=>(hw _).le,fun i=>hv _,hX,hy'⟩

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

noncomputable def weightedEigenket (A : GirardGourTwoQubitMatrix) (hA : A.PosSemidef) (i : Q) : Q → ℂ :=
  (Real.sqrt (hA.isHermitian.eigenvalues i):ℂ) • (hA.isHermitian.eigenvectorBasis i : Q → ℂ)

lemma spectral_weighted (A : GirardGourTwoQubitMatrix) (hA : A.PosSemidef) : A=∑ i,vecMulVec (weightedEigenket A hA i) (star (weightedEigenket A hA i)) := by
  have hs := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  ext i j
  have hh := congrArg (fun M : GirardGourTwoQubitMatrix=>M i j) hs
  change A i j=((hA.isHermitian.eigenvectorUnitary:Matrix Q Q ℂ)*diagonal (fun k=>(hA.isHermitian.eigenvalues k:ℂ))*(hA.isHermitian.eigenvectorUnitary:Matrix Q Q ℂ)ᴴ) i j at hh
  rw [Matrix.mul_apply] at hh
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.IsHermitian.eigenvectorUnitary_apply] at hh
  rw [hh,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [weightedEigenket,vecMulVec_apply,Pi.smul_apply,Pi.star_apply,smul_eq_mul,star_mul,Complex.star_def,Complex.conj_ofReal]
  have he : (Real.sqrt (hA.isHermitian.eigenvalues k):ℂ)^2=(hA.isHermitian.eigenvalues k:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (hA.eigenvalues_nonneg k)]
  rw [←he]
  ring

lemma weighted_zero_outside (A : GirardGourTwoQubitMatrix) (hA : A.PosSemidef) (i : Q) (hi : i∉positiveSupport A hA) : weightedEigenket A hA i=0 := by
  have h0 : hA.isHermitian.eigenvalues i=0 := by
    unfold positiveSupport at hi
    simp at hi
    exact le_antisymm hi (hA.eigenvalues_nonneg i)
  simp [weightedEigenket,h0]

lemma spectral_two_terms (A : GirardGourTwoQubitMatrix) (hA : A.PosSemidef) (hr : (positiveSupport A hA).card ≤ 2) :
    ∃ v w : Q → ℂ, A=vecMulVec v (star v)+vecMulVec w (star w) := by
  classical
  let S := positiveSupport A hA
  have he : A=∑ i∈S,vecMulVec (weightedEigenket A hA i) (star (weightedEigenket A hA i)) := by
    calc
      A = ∑ i,vecMulVec (weightedEigenket A hA i) (star (weightedEigenket A hA i)) := spectral_weighted A hA
      _ = _ := (Finset.sum_subset (Finset.subset_univ S) (f := fun i => vecMulVec (weightedEigenket A hA i) (star (weightedEigenket A hA i))) (by
        intro i _ hi
        rw [weighted_zero_outside A hA i hi]
        simp)).symm
  have hs : S.card ≤ 2 := hr
  by_cases h0 : S.card=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    refine ⟨0,0,?_⟩
    refine he.trans ?_
    rw [hS]; simp
  · by_cases h1 : S.card=1
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
      refine ⟨weightedEigenket A hA i,0,?_⟩
      refine he.trans ?_
      rw [hi]; simp
    · have h2 : S.card=2 := by omega
      obtain ⟨i,j,hij,hS⟩ := Finset.card_eq_two.mp h2
      refine ⟨weightedEigenket A hA i,weightedEigenket A hA j,?_⟩
      exact he.trans (by rw [hS,Finset.sum_insert (by simpa using hij),Finset.sum_singleton])

lemma product_rotation (v w : Q → ℂ) (z : ℂ) :
    let q := (1/Real.sqrt (1+‖z‖^2):ℝ)
    let e := (q:ℂ) • (v+z • w)
    let f := (q:ℂ) • (-star z • v+w)
    vecMulVec v (star v)+vecMulVec w (star w)=vecMulVec e (star e)+vecMulVec f (star f) := by
  dsimp only
  let q := 1/Real.sqrt (1+‖z‖^2)
  have hq : q^2*(1+‖z‖^2)=1 := by
    dsimp [q]
    have hn : Real.sqrt (1+‖z‖^2)≠0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  have hqC : (q:ℂ)^2*(1+star z*z)=1 := by
    rw [Complex.star_def,Complex.normSq_eq_conj_mul_self.symm,Complex.normSq_eq_norm_sq]
    exact_mod_cast hq
  change vecMulVec v (star v)+vecMulVec w (star w)=vecMulVec ((q:ℂ) • (v+z • w)) (star ((q:ℂ) • (v+z • w)))+vecMulVec ((q:ℂ) • (-star z • v+w)) (star ((q:ℂ) • (-star z • v+w)))
  ext i j
  simp [vecMulVec_apply,Pi.smul_apply,star_add]
  simp only [Complex.star_def] at hqC ⊢
  linear_combination - (v i * (starRingEnd ℂ) (v j)+w i * (starRingEnd ℂ) (w j)) * hqC

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

def wordDet (v : Q → ℂ) : ℂ := v (0,0)*v (1,1)-v (0,1)*v (1,0)

lemma wordDet_smul (a : ℂ) (v : Q → ℂ) : wordDet (a • v)=a^2*wordDet v := by
  simp [wordDet,Pi.smul_apply,smul_eq_mul]
  ring

lemma two_terms_product (v w : Q → ℂ) : ∃ f e : Q → ℂ,
    wordDet e=0 ∧ vecMulVec v (star v)+vecMulVec w (star w)=vecMulVec f (star f)+vecMulVec e (star e) := by
  by_cases hw : wordDet w=0
  · exact ⟨v,w,hw,rfl⟩
  let p : Polynomial ℂ := Polynomial.C (wordDet w)*Polynomial.X^2+
    Polynomial.C (v (0,0)*w (1,1)+w (0,0)*v (1,1)-v (0,1)*w (1,0)-w (0,1)*v (1,0))*Polynomial.X+Polynomial.C (wordDet v)
  have hp : p.degree≠0 := by rw [Polynomial.degree_quadratic hw]; norm_num
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p hp
  have hd : wordDet (v+z • w)=0 := by
    have hroot : p.eval z=0 := hz
    simp [p,wordDet,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hroot ⊢
    linear_combination hroot
  let q := (1/Real.sqrt (1+‖z‖^2):ℝ)
  refine ⟨(q:ℂ) • (-star z • v+w),(q:ℂ) • (v+z • w),by rw [wordDet_smul,hd,mul_zero],?_⟩
  have h := product_rotation v w z
  dsimp only at h
  exact h.trans (add_comm _ _)

noncomputable def weight (v : Q → ℂ) : ℝ := ∑ i,‖v i‖^2

lemma weight_nonneg (v : Q → ℂ) : 0 ≤ weight v := by unfold weight; positivity

lemma weight_zero (v : Q → ℂ) (h : weight v=0) : v=0 := by
  funext i
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>sq_nonneg ‖v j‖)).mp h i (Finset.mem_univ i)
  simpa using h0

noncomputable def normalized (v : Q → ℂ) : Q → ℂ := if weight v=0 then ket10 else (1/Real.sqrt (weight v):ℝ) • v

lemma normalized_unit (v : Q → ℂ) : normalized v∈unitWords := by
  unfold normalized
  split
  · exact ket10_norm
  · rename_i h
    have hw : 0<weight v := lt_of_le_of_ne (weight_nonneg v) (Ne.symm h)
    have hs : Real.sqrt (weight v)≠0 := (Real.sqrt_pos.mpr hw).ne'
    change ∑ i : Q,‖(1/Real.sqrt (weight v):ℝ) • v i‖^2=1
    simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (weight v)),mul_pow,←Finset.mul_sum]
    change (1/Real.sqrt (weight v))^2*weight v=1
    field_simp
    rw [Real.sq_sqrt hw.le]

lemma normalized_project (v : Q → ℂ) : (weight v:ℂ) • vecMulVec (normalized v) (star (normalized v))=vecMulVec v (star v) := by
  by_cases h : weight v=0
  · rw [h,Complex.ofReal_zero,zero_smul,weight_zero v h]
    simp
  · have hw : 0<weight v := lt_of_le_of_ne (weight_nonneg v) (Ne.symm h)
    have hs : Real.sqrt (weight v)≠0 := (Real.sqrt_pos.mpr hw).ne'
    have he : (weight v:ℂ)*(1/(Real.sqrt (weight v):ℂ))^2=1 := by
      have hh : (Real.sqrt (weight v):ℂ)^2=(weight v:ℂ) := by rw [←Complex.ofReal_pow,Real.sq_sqrt hw.le]
      rw [←hh]
      field_simp
    ext i j
    simp only [normalized,h,ite_false,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,Pi.smul_apply,Pi.star_apply,Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal]
    push_cast
    linear_combination (v i * (starRingEnd ℂ) (v j))*he

lemma normalized_product (v : Q → ℂ) (h : wordDet v=0) : wordDet (normalized v)=0 := by
  unfold normalized
  split
  · simp [wordDet,ket10]
  · rw [←Complex.coe_smul,wordDet_smul,h,mul_zero]

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma rank_two_ensemble (A : GirardGourTwoQubitMatrix) (hA : A.PosSemidef) (htr : A.trace=1)
    (hr : (positiveSupport A hA).card ≤ 2) :
    ∃ (p s : ℝ) (v e : Q → ℂ), 0 ≤ p ∧ 0 ≤ s ∧ p+s=1 ∧ v∈unitWords ∧ e∈unitWords ∧ wordDet e=0 ∧
      A=(p:ℂ) • vecMulVec v (star v)+(s:ℂ) • vecMulVec e (star e) := by
  obtain ⟨f,g,hfg⟩ := spectral_two_terms A hA hr
  obtain ⟨v,e,he,hve⟩ := two_terms_product f g
  let p := weight v
  let s := weight e
  have hA' : A=(p:ℂ) • vecMulVec (normalized v) (star (normalized v))+(s:ℂ) • vecMulVec (normalized e) (star (normalized e)) := by
    rw [normalized_project,normalized_project]
    exact hfg.trans hve
  have hps : p+s=1 := by
    have h := congrArg Matrix.trace hA'
    rw [htr,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,projector_trace _ (normalized_unit v),projector_trace _ (normalized_unit e)] at h
    have h' := congrArg Complex.re h
    simpa using h'.symm
  exact ⟨p,s,normalized v,normalized e,weight_nonneg v,weight_nonneg e,hps,normalized_unit v,normalized_unit e,normalized_product e he,hA'⟩

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma pt_hermitian (σ : GirardGourTwoQubitMatrix) (hσ : σ.PosSemidef) : (girardGourPartialTranspose σ).IsHermitian :=
  (partialTransposeLinear ⟨σ,hσ.isHermitian⟩).property

lemma trace_neg_le_shift (σ : GirardGourTwoQubitMatrix) (hσ : σ.PosSemidef) (t : ℝ) (ht : 0 ≤ t)
    (hshift : (girardGourPartialTranspose σ+(t:ℂ) • 1).PosSemidef) :
    ((girardGourPartialTranspose σ)⁻).trace.re ≤ t := by
  classical
  let A := girardGourPartialTranspose σ
  let hA := pt_hermitian σ hσ
  have heig (i : Q) : -t ≤ hA.eigenvalues i := by
    let v : Q → ℂ := hA.eigenvectorBasis i
    have hv : star v ⬝ᵥ v=1 := by
      rw [dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct]
      simp [v,hA.eigenvectorBasis.orthonormal.1]
    have hm : A*ᵥv=(hA.eigenvalues i:ℂ) • v := by
      funext k
      simpa [A,v,Pi.smul_apply,Complex.real_smul,smul_eq_mul] using congrFun (hA.mulVec_eigenvectorBasis i) k
    have hh := hshift.re_dotProduct_nonneg v
    change 0 ≤ (star v ⬝ᵥ ((A+(t:ℂ) • 1)*ᵥv)).re at hh
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hm,dotProduct_add,dotProduct_smul,dotProduct_smul,hv] at hh
    simp [smul_eq_mul] at hh
    linarith
  change (A⁻).trace.re ≤ t
  rw [trace_neg_eigen A hA]
  by_cases h : ∃ i,hA.eigenvalues i<0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact max_le ht (by linarith [heig i])
    · intro j _ hj
      have hnon : 0 ≤ hA.eigenvalues j := by
        by_contra! hneg
        exact hj (negative_eigenvalue_unique σ hσ hA j i hneg hi)
      simp [max_eq_left (by linarith : -hA.eigenvalues j ≤ 0)]
    · simp
  · push Not at h
    have hz : ∑ i,max 0 (-hA.eigenvalues i)=0 := Finset.sum_eq_zero (fun i _ => max_eq_left (by linarith [h i]))
    rwa [hz]

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators Kronecker
namespace BinegativityStudy

abbrev BitMat := Matrix (Fin 2) (Fin 2) ℂ

lemma kron_action (U W : BitMat) (m : BitMat) :
    (U ⊗ₖ W)*ᵥ(fun (i,j) => m i j) = fun (i,j) => (U*m*W.transpose) i j := by
  funext ⟨i,j⟩
  simp [Matrix.mulVec,Matrix.mul_apply,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

lemma unitary_det_norm (U : unitaryGroup (Fin 2) ℂ) : ‖(U:BitMat).det‖=1 := by
  have hu : (U:BitMat)*(U:BitMat)ᴴ=1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have h := congrArg (fun M : BitMat => ‖M.det‖) hu
  rw [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,Matrix.det_one,norm_one] at h
  nlinarith [norm_nonneg (U:BitMat).det]

lemma svd_word (v : Q → ℂ) :
    ∃ (U W : unitaryGroup (Fin 2) ℂ) (a b : ℝ),
      0  ≤  a ∧ 0  ≤  b ∧ v=((U:BitMat) ⊗ₖ ((W:BitMat).map star))*ᵥvec4 a 0 0 b ∧ ‖wordDet v‖=a*b := by
  let A : BitMat := fun i j => v (i,j)
  let H : (Aᴴ*A).IsHermitian := by simpa using Matrix.isHermitian_mul_conjTranspose_self Aᴴ
  obtain ⟨U,W,h⟩ := D5.S3.Quantum.Foundation.FiniteTraceDistance.exists_svd_sqrt_eigenvalues A
  let a := Real.sqrt (H.eigenvalues 0)
  let b := Real.sqrt (H.eigenvalues 1)
  let D : BitMat := diagonal ![(a:ℂ),(b:ℂ)]
  have hd : (fun i => (Real.sqrt (H.eigenvalues i):ℂ)) = ![(a:ℂ),(b:ℂ)] := by
    funext i
    fin_cases i <;> rfl
  change A=(U:BitMat)*diagonal (fun i => (Real.sqrt (H.eigenvalues i):ℂ))*(W:BitMat)ᴴ at h
  rw [hd] at h
  change A=(U:BitMat)*D*(W:BitMat)ᴴ at h
  have hdv : (fun (i,j) => D i j) = vec4 a 0 0 b := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [D,vec4]
  refine ⟨U,W,a,b,Real.sqrt_nonneg _,Real.sqrt_nonneg _,?_,?_⟩
  · rw [←hdv,kron_action]
    have hbar : ((W:BitMat).map star).transpose=(W:BitMat)ᴴ := rfl
    rw [hbar,←h]
  · have hA : A.det=wordDet v := by rw [Matrix.det_fin_two]; rfl
    rw [←hA,h,Matrix.det_mul,Matrix.det_mul,norm_mul,norm_mul,Matrix.det_conjTranspose,norm_star,
      unitary_det_norm U,unitary_det_norm W,one_mul,mul_one]
    simp [D,Fin.prod_univ_two,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ a from Real.sqrt_nonneg _),abs_of_nonneg (show 0 ≤ b from Real.sqrt_nonneg _)]

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators Kronecker
namespace BinegativityStudy

lemma kron_wordDet (U W : BitMat) (v : Q → ℂ) :
    wordDet ((U ⊗ₖ W)*ᵥv)=U.det*wordDet v*W.det := by
  let A : BitMat := fun i j=>v (i,j)
  have ha : A.det=wordDet v := by rw [Matrix.det_fin_two]; rfl
  have h := kron_action U W A
  change (U ⊗ₖ W)*ᵥv=fun (i,j)=>(U*A*W.transpose) i j at h
  rw [h]
  change (U*A*W.transpose) 0 0 * (U*A*W.transpose) 1 1 - (U*A*W.transpose) 0 1 * (U*A*W.transpose) 1 0 = _
  rw [←Matrix.det_fin_two,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ha]

lemma wordNorm_dot (v : Q → ℂ) : (star v ⬝ᵥ v).re=∑ i,‖v i‖^2 := by
  simp [dotProduct,Complex.re_sum,Pi.star_apply,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]

lemma unitary_word (K : GirardGourTwoQubitMatrix) (hK : Kᴴ*K=1) (v : Q → ℂ) (hv : v∈unitWords) : K*ᵥv∈unitWords := by
  have h := wordNorm_dot (K*ᵥv)
  rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hK,Matrix.one_mulVec,wordNorm_dot] at h
  exact h.symm.trans hv

lemma conjugate_project (K : GirardGourTwoQubitMatrix) (v : Q → ℂ) :
    K*vecMulVec v (star v)*Kᴴ=vecMulVec (K*ᵥv) (star (K*ᵥv)) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]

lemma pt_kron (ρ : GirardGourTwoQubitMatrix) (U W : BitMat) :
    girardGourPartialTranspose ((U ⊗ₖ W)*ρ*(U ⊗ₖ W)ᴴ)=
    (U ⊗ₖ W.map star)*girardGourPartialTranspose ρ*(U ⊗ₖ W.map star)ᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [girardGourPartialTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

lemma partialTranspose_add_smul (p s : ℝ) (A B : GirardGourTwoQubitMatrix) :
    girardGourPartialTranspose ((p:ℂ) • A+(s:ℂ) • B)=(p:ℂ) • girardGourPartialTranspose A+(s:ℂ) • girardGourPartialTranspose B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rfl

lemma pure_product_pt (v : Q → ℂ) (hv : v∈unitWords) (hd : wordDet v=0) :
    ∃ e : Q → ℂ, e∈unitWords ∧ e (0,0)*e (1,1)=e (0,1)*e (1,0) ∧
      girardGourPartialTranspose (vecMulVec v (star v))=vecMulVec e (star e) := by
  obtain ⟨a,b,hv'⟩ := zero_det_product v (sub_eq_zero.mp hd)
  let e : Q → ℂ := fun x => a x.1 * star (b x.2)
  refine ⟨e,?_,?_,?_⟩
  · change ∑ i,‖e i‖^2=1
    change ∑ i,‖v i‖^2=1 at hv
    rw [hv'] at hv
    simpa [e,norm_mul,norm_star] using hv
  · dsimp [e]; ring
  · rw [hv']; ext ⟨i,j⟩ ⟨k,l⟩
    simp [e,girardGourPartialTranspose,vecMulVec_apply,star_mul]
    ring

lemma pt_schmidt (p a b : ℝ) : girardGourPartialTranspose ((p:ℂ) • vecMulVec (vec4 a 0 0 b) (star (vec4 a 0 0 b)))=
    block (p*a^2) 0 0 (p*b^2) (p*a*b) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [girardGourPartialTranspose,vec4,block,vecMulVec_apply,Complex.ofReal_mul,Complex.ofReal_pow] <;> try ring <;> simp

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators Kronecker
namespace BinegativityStudy

-- Positive and negative spectral parts are preserved by unitary conjugation.
-- The same argument appears in TrureTuring's TwoQubitBinegativityLowerBound.
lemma neg_trace_unitary (A K : GirardGourTwoQubitMatrix) (hA : A.IsHermitian) (hK : Kᴴ*K=1) :
    ((K*A*Kᴴ)⁻).trace.re=(A⁻).trace.re := by
  have hsplit : K*A*Kᴴ=K*A⁺*Kᴴ-K*A⁻*Kᴴ := by
    rw [←sub_mul,←mul_sub,CFC.posPart_sub_negPart A hA]
  have horth : (K*A⁺*Kᴴ)*(K*A⁻*Kᴴ)=0 := by
    calc
      _ = K*A⁺*(Kᴴ*K)*A⁻*Kᴴ := by simp only [Matrix.mul_assoc]
      _ = K*(A⁺*A⁻)*Kᴴ := by rw [hK]; simp only [Matrix.mul_one,Matrix.mul_assoc]
      _ = 0 := by rw [CFC.posPart_mul_negPart]; simp
  rw [(CFC.posPart_negPart_unique hsplit horth
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)).mul_mul_conjTranspose_same K).nonneg
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)).mul_mul_conjTranspose_same K).nonneg).2,
    Matrix.trace_mul_cycle,hK,Matrix.one_mul]

lemma norm_wordDet_le (v : Q → ℂ) (hv : v∈unitWords) : 2*‖wordDet v‖ ≤ 1 := by
  obtain ⟨U,W,a,b,ha,hb,hv',hd⟩ := svd_word v
  let K := (U:BitMat) ⊗ₖ ((W:BitMat).map star)
  have hKm : K∈unitaryGroup Q ℂ :=
    Matrix.kronecker_mem_unitary U.property (Matrix.map_star_mem_unitaryGroup_iff.mpr W.property)
  have hK : Kᴴ*K=1 := Matrix.mem_unitaryGroup_iff'.mp hKm
  have hnorm : a^2+b^2=1 := by
    have h := wordNorm_dot (K*ᵥvec4 a 0 0 b)
    rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hK,Matrix.one_mulVec,wordNorm_dot,←hv'] at h
    change ∑ i,‖v i‖^2=1 at hv
    rw [hv] at h
    simpa [vec4,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] using h
  rw [hd]
  nlinarith [sq_nonneg (a-b)]

lemma pure_product_neg_bound (p s : ℝ) (v e : Q → ℂ) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (_hv : v∈unitWords) (he : e∈unitWords) (hdet : wordDet e=0) :
    Real.sqrt (s^2+(2*p*‖wordDet v‖)^2)-s ≤
      2*((girardGourPartialTranspose ((p:ℂ) • vecMulVec v (star v)+(s:ℂ) • vecMulVec e (star e)))⁻).trace.re := by
  obtain ⟨U,W,a,b,ha,hb,hv',hd⟩ := svd_word v
  let V : BitMat := (W:BitMat).map star
  let K := (U:BitMat) ⊗ₖ V
  have hKm : K∈unitaryGroup Q ℂ :=
    Matrix.kronecker_mem_unitary U.property (Matrix.map_star_mem_unitaryGroup_iff.mpr W.property)
  have hK : Kᴴ*K=1 := Matrix.mem_unitaryGroup_iff'.mp hKm
  have hK' : K*Kᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hKm
  let f := Kᴴ*ᵥe
  have hf : f∈unitWords := unitary_word _ (by simpa using hK') e he
  have hef : e=K*ᵥf := by rw [show K*ᵥf= (K*Kᴴ)*ᵥe by rw [Matrix.mulVec_mulVec],hK',Matrix.one_mulVec]
  have hdf : wordDet f=0 := by
    have h := hdet
    rw [hef,kron_wordDet] at h
    have hu : (U:BitMat).det≠0 := by
      intro hz
      simpa [hz] using unitary_det_norm U
    have hV : V.det≠0 := by
      have hh : ‖V.det‖=1 := unitary_det_norm ⟨V,Matrix.map_star_mem_unitaryGroup_iff.mpr W.property⟩
      intro hz
      simp [hz] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hV)).resolve_left hu
  let σ := (p:ℂ) • vecMulVec (vec4 a 0 0 b) (star (vec4 a 0 0 b))+(s:ℂ) • vecMulVec f (star f)
  have hσ : σ.PosSemidef :=
    ((Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr hp)).add
      ((Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr hs))
  have hconj : (p:ℂ) • vecMulVec v (star v)+(s:ℂ) • vecMulVec e (star e)=K*σ*Kᴴ := by
    conv_lhs => rw [hv',hef]
    simp only [σ,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,conjugate_project]
    rfl
  let L := (U:BitMat) ⊗ₖ V.map star
  have hL : Lᴴ*L=1 := Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.kronecker_mem_unitary U.property (Matrix.map_star_mem_unitaryGroup_iff.mpr
      (Matrix.map_star_mem_unitaryGroup_iff.mpr W.property)))
  have hpt : girardGourPartialTranspose (K*σ*Kᴴ)=L*girardGourPartialTranspose σ*Lᴴ :=
    pt_kron σ (U:BitMat) V
  rw [hconj,hpt,neg_trace_unitary _ _ (pt_hermitian σ hσ) hL,hd]
  obtain ⟨g,hg,hprod,hgpt⟩ := pure_product_pt f hf hdf
  have hform : girardGourPartialTranspose σ=block (p*a^2) 0 0 (p*b^2) (p*a*b)+(s:ℂ) • vecMulVec g (star g) := by
    unfold σ
    rw [partialTranspose_add_smul]
    have h := pt_schmidt p a b
    rw [←hgpt]
    -- scalar multiplication commutes with partial transpose
    have h1 : (p:ℂ) • girardGourPartialTranspose (vecMulVec (vec4 a 0 0 b) (star (vec4 a 0 0 b))) =
        girardGourPartialTranspose ((p:ℂ) • vecMulVec (vec4 a 0 0 b) (star (vec4 a 0 0 b))) := rfl
    rw [h1,h]
  rw [hform]
  have hbnd := canonical_rank_two (p*a^2) (p*b^2) (p*a*b) s g
    (by positivity) (by positivity) (by positivity) hs (by ring) hg hprod
  have hscalar : (2*p*(a*b))^2=4*(p*a*b)^2 := by ring
  rw [hscalar]
  exact hbnd

end BinegativityStudy

open Matrix Finset Set Filter
open scoped MatrixOrder ComplexOrder BigOperators Topology
namespace BinegativityStudy

noncomputable def concurrenceAtNegativity (n : ℝ) : ℝ := Real.sqrt (2*n*(n+1))-n

lemma concurrenceAtNegativity_nonneg {n : ℝ} (hn : 0 ≤ n) :
    0 ≤ concurrenceAtNegativity n := by
  unfold concurrenceAtNegativity
  have h := Real.sq_sqrt (show 0 ≤ 2*n*(n+1) by positivity)
  nlinarith [Real.sqrt_nonneg (2*n*(n+1))]

lemma rank_two_belowRoof (X : Herm Q) (t : ℝ) (ht : 0 ≤ t) (hx : X∈admissible t)
    (hr : (positiveSupport X.1 hx.1).card ≤ 2) :
    X∈belowRoof (min 1 (concurrenceAtNegativity (2*t))) := by
  obtain ⟨p,s,v,e,hp,hs,hps,hv,he,hdet,hX⟩ := rank_two_ensemble X.1 hx.1 hx.2.1 hr
  let c := 2*p*‖wordDet v‖
  have hc : 0 ≤ c := by positivity
  have hcp : c ≤ p := by
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_left (norm_wordDet_le v hv) hp]
  have h1 : c ≤ 1 := by linarith
  have hneg := pure_product_neg_bound p s v e hp hs hv he hdet
  rw [←hX] at hneg
  have htrace := trace_neg_le_shift X.1 hx.1 t ht hx.2.2
  have hroot : Real.sqrt (s^2+c^2) ≤ s+2*t := by
    change Real.sqrt (s^2+c^2)-s ≤ 2*((girardGourPartialTranspose X.1)⁻).trace.re at hneg
    linarith
  have hsquare := (Real.sqrt_le_iff.mp hroot).2
  have hc2 : c ≤ concurrenceAtNegativity (2*t) := by
    unfold concurrenceAtNegativity
    have h : c+2*t ≤ Real.sqrt (2*(2*t)*(2*t+1)) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg ht (show 0 ≤ 1-c-s by linarith)]
    linarith
  apply roof_mem_of_ensemble _ X 2 ![p,s] ![v,e]
  · intro i
    fin_cases i
    · exact hp
    · exact hs
  · simpa [Fin.sum_univ_two] using hps
  · intro i
    fin_cases i
    · exact hv
    · exact he
  · simpa [Fin.sum_univ_two] using hX
  · have he0 : girardGourPureConcurrence e=0 := by
      change 2*‖wordDet e‖=0
      simp [hdet]
    have hv0 : girardGourPureConcurrence v=2*‖wordDet v‖ := rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hv0, he0, mul_zero, add_zero]
    convert le_min h1 hc2 using 1
    dsimp [c]; ring

lemma admissible_belowRoof (t : ℝ) (ht : 0<t) :
    admissible t ⊆ belowRoof (min 1 (concurrenceAtNegativity (2*t))) := by
  apply cover_admissible _ _ (roof_closed _) (roof_convex _)
  intro X hx
  exact rank_two_belowRoof X t ht.le hx.1 (extreme_rank_le_two t ht X hx)

lemma psd_shift_of_neg_trace (A : GirardGourTwoQubitMatrix) (hA : A.IsHermitian) (t : ℝ)
    (ht : (A⁻).trace.re ≤ t) : (A+(t:ℂ) • 1).PosSemidef := by
  classical
  rw [trace_neg_eigen A hA] at ht
  have heig (i : Q) : 0 ≤ hA.eigenvalues i+t := by
    have h : -hA.eigenvalues i ≤ t := calc
      _ ≤ max 0 (-hA.eigenvalues i) := le_max_right _ _
      _ ≤ ∑ j,max 0 (-hA.eigenvalues j) :=
        Finset.single_le_sum (f:=fun j=>max 0 (-hA.eigenvalues j)) (fun j _=>le_max_left _ _) (Finset.mem_univ i)
      _ ≤ t := ht
    linarith
  let U := hA.eigenvectorUnitary
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hdiag : diagonal (fun i => ((hA.eigenvalues i+t:ℝ):ℂ)) =
      diagonal (fun i => (hA.eigenvalues i:ℂ))+(t:ℂ) • 1 := by
    ext i j
    by_cases hij : i=j
    · simp [Matrix.one_apply,hij]
    · simp [Matrix.diagonal_apply,hij]
  have hs : (U:Matrix Q Q ℂ)*((t:ℂ) • 1)*(U:Matrix Q Q ℂ)ᴴ=(t:ℂ) • 1 := by
    rw [mul_smul_comm,smul_mul_assoc,Matrix.mul_one]
    change (t:ℂ) • ((U:Matrix Q Q ℂ)*star (U:Matrix Q Q ℂ))=_
    rw [show (U:Matrix Q Q ℂ)*star (U:Matrix Q Q ℂ)=1 from Unitary.coe_mul_star_self U]
  have h : (U:Matrix Q Q ℂ)*diagonal (fun i=>((hA.eigenvalues i+t:ℝ):ℂ))*(U:Matrix Q Q ℂ)ᴴ =
      A+(t:ℂ) • 1 := by
    rw [hdiag,Matrix.mul_add,Matrix.add_mul,hs]
    exact congrArg (fun M : Matrix Q Q ℂ => M+(t:ℂ) • 1) hspec.symm
  rw [←h]
  exact (Matrix.PosSemidef.diagonal (fun i=>Complex.zero_le_real.mpr (heig i))).mul_mul_conjTranspose_same _

lemma concurrence_le_negativity_curve (σ : GirardGourTwoQubitMatrix) (hσ : girardGourIsDensity σ) :
    let n := 2*((girardGourPartialTranspose σ)⁻).trace.re
    girardGourConcurrence σ ≤ min 1 (concurrenceAtNegativity n) := by
  dsimp only
  let A := girardGourPartialTranspose σ
  let a := (A⁻).trace.re
  have ha : 0 ≤ a := ((Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)).trace_nonneg).1
  have hcont : Continuous (fun t : ℝ => min 1 (concurrenceAtNegativity (2*t))) := by
    unfold concurrenceAtNegativity
    fun_prop
  have hlim := hcont.continuousAt (x:=a) |>.continuousWithinAt (s:=Ioi a)
  show girardGourConcurrence σ ≤ min 1 (concurrenceAtNegativity (2*a))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s:=Ioi a)] with t ht
  have hat : a<t := ht
  let X : Herm Q := ⟨σ,hσ.1.isHermitian⟩
  have hX : X∈admissible t := ⟨hσ.1,hσ.2,psd_shift_of_neg_trace A (pt_hermitian σ hσ.1) t hat.le⟩
  exact roof_implies_bound _ X (admissible_belowRoof t (ha.trans_lt hat) hX)

end BinegativityStudy

open Matrix Finset Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma negativity_curve_le_one (n : ℝ) (hn : 0 ≤ n) (hn1 : n ≤ 1) : concurrenceAtNegativity n ≤ 1 := by
  unfold concurrenceAtNegativity
  have h := (Real.sqrt_le_iff.mpr ⟨by linarith,show 2*n*(n+1) ≤ (1+n)^2 by nlinarith⟩)
  linarith

lemma radicand_pos (c : ℝ) : 0 < (1-c)^2+c^2 := by
  nlinarith [sq_nonneg (2*c-1)]

lemma ratio_monotone (c d : ℝ) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    c/Real.sqrt ((1-c)^2+c^2) ≤ d/Real.sqrt ((1-d)^2+d^2) := by
  have hd0 := hc.trans hcd
  have hrc := Real.sqrt_pos.2 (radicand_pos c)
  have hrd := Real.sqrt_pos.2 (radicand_pos d)
  apply (div_le_div_iff₀ hrc hrd).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have hprod : c*(1-d) ≤ d*(1-c) := by linarith
  have hsq := (sq_le_sq₀ (mul_nonneg hc (by linarith)) (mul_nonneg hd0 (by linarith))).mpr hprod
  rw [mul_pow,mul_pow,Real.sq_sqrt (radicand_pos c).le,Real.sq_sqrt (radicand_pos d).le]
  nlinarith only [hsq]

lemma fixed_concurrence_of_curve (c n : ℝ) (hc : 0 ≤ c) (hn : 0 ≤ n) (hn1 : n ≤ 1)
    (hcd : c ≤ concurrenceAtNegativity n) :
    girardGourFixedConcurrenceBound c ≤
      n/2*(1+concurrenceAtNegativity n/Real.sqrt ((1-concurrenceAtNegativity n)^2+(concurrenceAtNegativity n)^2)) := by
  let d := concurrenceAtNegativity n
  have hd : d ≤ 1 := negativity_curve_le_one n hn hn1
  have hc1 := hcd.trans hd
  have hroot : c+n ≤ Real.sqrt (2*n*(n+1)) := by
    unfold concurrenceAtNegativity at hcd
    linarith
  have hsquare := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hroot
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2*n*(n+1))] at hsquare
  have hnu : girardGourNuAtConcurrence c ≤ n := by
    unfold girardGourNuAtConcurrence
    have h : Real.sqrt ((1-c)^2+c^2) ≤ n+1-c := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith,by nlinarith only [hsquare]⟩
    linarith
  unfold girardGourFixedConcurrenceBound
  change girardGourNuAtConcurrence c / 2 * (1 + c / Real.sqrt ((1-c)^2+c^2)) ≤ n/2*(1+d/Real.sqrt ((1-d)^2+d^2))
  have hratio : 1 + c/Real.sqrt ((1-c)^2+c^2) ≤ 1 + d/Real.sqrt ((1-d)^2+d^2) := by linarith [ratio_monotone c d hc hcd hd]
  apply mul_le_mul (by linarith) hratio
  · positivity
  · positivity

end BinegativityStudy
