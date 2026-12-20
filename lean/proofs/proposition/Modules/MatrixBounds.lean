import Target
import Mathlib
import D5.S3.Quantum.Foundation.FiniteTraceDistance

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

abbrev Q := Fin 2 × Fin 2

lemma trace_entry (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → Q → ℂ)
    (x y : Q) :
    (∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i))) x y =
      ∑ i, (p i : ℂ) * (ψ i x * star (ψ i y)) := by
  simp [Matrix.sum_apply, Matrix.vecMulVec]

lemma entry_real (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → Q → ℂ) (x : Q) :
    ((∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i))) x x).re = ∑ i,p i*‖ψ i x‖^2 := by
  rw [trace_entry]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def,Complex.mul_conj,←Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma sigma_diagonal (c : ℝ) : (girardGourSigma c (0,0) (0,0)).re=c/2 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs : Real.sqrt 2 ^ 2=2 := Real.sq_sqrt (by norm_num)
  simp [girardGourSigma, Matrix.vecMulVec,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  rw [hs]

lemma sigma_zero (c : ℝ) : girardGourSigma c (0,1) (0,1)=0 := by
  norm_num [girardGourSigma,Matrix.vecMulVec]

lemma sigma_equal_entries (c : ℝ) :
    girardGourSigma c (0,0) (0,0)+girardGourSigma c (1,1) (1,1)-
    girardGourSigma c (0,0) (1,1)-girardGourSigma c (1,1) (0,0)=0 := by
  simp [girardGourSigma,Matrix.vecMulVec]

lemma supported_concurrence (c : ℝ) (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → Q → ℂ)
    (hp : ∀ i,0≤p i)
    (hσ : girardGourSigma c = ∑ i,(p i : ℂ) • vecMulVec (ψ i) (star (ψ i))) :
    ∑ i,p i*girardGourPureConcurrence (ψ i)=c := by
  classical
  have hz : ∑ i,p i*‖ψ i (0,1)‖^2=0 := by
    rw [←entry_real,←hσ,sigma_zero]
    norm_num
  have hzEach (i : Fin k) : p i*‖ψ i (0,1)‖^2=0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (sq_nonneg _))).mp hz i (Finset.mem_univ i)
  have he : ∑ i,p i*‖ψ i (0,0)-ψ i (1,1)‖^2=0 := by
    have h := congrArg Complex.re (sigma_equal_entries c)
    rw [hσ] at h
    simp only [Complex.sub_re,Complex.add_re,Complex.zero_re] at h
    rw [trace_entry,trace_entry,trace_entry,trace_entry] at h
    simp_rw [Complex.re_sum] at h
    rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib] at h
    rw [←h]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.sq_norm,Complex.normSq_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.star_def,Complex.conj_re,Complex.conj_im]
    rw [Complex.normSq_apply,Complex.normSq_apply]
    ring
  have heEach (i : Fin k) : p i*‖ψ i (0,0)-ψ i (1,1)‖^2=0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (sq_nonneg _))).mp he i (Finset.mem_univ i)
  have hf (i : Fin k) : p i*girardGourPureConcurrence (ψ i)=2*(p i*‖ψ i (0,0)‖^2) := by
    by_cases hpi:p i=0
    · simp [hpi]
    · have h01 : ψ i (0,1)=0 := by
        have h := (mul_eq_zero.mp (hzEach i)).resolve_left hpi
        simpa using h
      have h00 : ψ i (0,0)=ψ i (1,1) := by
        have h := (mul_eq_zero.mp (heEach i)).resolve_left hpi
        simpa [sub_eq_zero] using h
      unfold girardGourPureConcurrence
      rw [h01,zero_mul,sub_zero,←h00,norm_mul,pow_two]
      ring
  simp_rw [hf,←Finset.mul_sum]
  rw [←entry_real,←hσ,sigma_diagonal]
  ring

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

noncomputable def bell : Q → ℂ := fun (i,j) => if i=j then ((1/Real.sqrt 2:ℝ):ℂ) else 0

def ket10 : Q → ℂ := fun x => if x=(1,0) then 1 else 0

noncomputable def states : Fin 2 → Q → ℂ := ![bell,ket10]

def weights (c : ℝ) : Fin 2 → ℝ := ![c,1-c]

lemma bell_norm : ∑ x : Q, ‖bell x‖^2=1 := by
  have hs : Real.sqrt 2 ^ 2=2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  simp [bell,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg 2)]
  field_simp
  norm_num

lemma ket10_norm : ∑ x : Q,‖ket10 x‖^2=1 := by
  norm_num [ket10,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma states_norm (i : Fin 2) : ∑ x : Q,‖states i x‖^2=1 := by
  fin_cases i
  · exact bell_norm
  · exact ket10_norm

lemma weights_nonnegative (c : ℝ) (hc : 0≤c) (hc' : c≤1) : ∀ i,0≤weights c i := by
  intro i
  fin_cases i <;> simp [weights] <;> linarith

lemma sigma_decomp (c : ℝ) : girardGourSigma c=∑ i : Fin 2,(weights c i : ℂ) • vecMulVec (states i) (star (states i)) := by
  rw [Fin.sum_univ_two]
  rfl

lemma sigma_concurrence (c : ℝ) (hc : 0≤c) (hc' : c≤1) : girardGourConcurrence (girardGourSigma c)=c := by
  classical
  have he := supported_concurrence c 2 (weights c) states (weights_nonnegative c hc hc') (sigma_decomp c)
  unfold girardGourConcurrence
  have hset : {s : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → Q → ℂ), (∀ i,0≤p i) ∧ (∀ i,∑ x,‖ψ i x‖^2=1) ∧ girardGourSigma c=∑ i,(p i:ℂ) • vecMulVec (ψ i) (star (ψ i)) ∧ s=∑ i,p i*girardGourPureConcurrence (ψ i)} = {c} := by
    ext s
    constructor
    · rintro ⟨k,p,ψ,hp,hψ,hσ,rfl⟩
      exact Set.mem_singleton_iff.mpr (supported_concurrence c k p ψ hp hσ)
    · intro hs
      have h : s=c := Set.mem_singleton_iff.mp hs
      exact ⟨2,weights c,states,weights_nonnegative c hc hc',states_norm,sigma_decomp c,h.trans he.symm⟩
  rw [hset,csInf_singleton]

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma projector_trace (v : Q → ℂ) (hv : ∑ x,‖v x‖^2=1) : (vecMulVec v (star v)).trace=1 := by
  rw [Matrix.trace_vecMulVec]
  unfold dotProduct
  simp_rw [Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [←Complex.ofReal_sum,hv,Complex.ofReal_one]

lemma sigma_density (c : ℝ) (hc : 0≤c) (hc' : c≤1) : girardGourIsDensity (girardGourSigma c) := by
  rw [girardGourIsDensity,sigma_decomp c,Fin.sum_univ_two]
  constructor
  · apply Matrix.PosSemidef.add
    · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast weights_nonnegative c hc hc' 0)
    · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast weights_nonnegative c hc hc' 1)
  · rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,projector_trace _ (states_norm 0),projector_trace _ (states_norm 1)]
    simp [weights]

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

noncomputable def vec4 (a b c d : ℝ) : Q → ℂ := fun (i,j) =>
  if i=0 then if j=0 then (a:ℂ) else (b:ℂ) else if j=0 then (c:ℂ) else (d:ℂ)

noncomputable def project (a b c d : ℝ) : GirardGourTwoQubitMatrix :=
  vecMulVec (vec4 a b c d) (star (vec4 a b c d))

lemma project_psd (a b c d r : ℝ) (hr : 0≤r) : ((r:ℂ) • project a b c d).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr hr)

noncomputable def block (a b c d e : ℝ) : GirardGourTwoQubitMatrix :=
  fun (i,j) (k,l) => if (i,j)=(k,l) then vec4 a b c d (i,j)
  else if ((i,j)=(0,1) ∧ (k,l)=(1,0)) ∨ ((i,j)=(1,0) ∧ (k,l)=(0,1)) then (e:ℂ) else 0

theorem sigma_pt (c : ℝ) : girardGourPartialTranspose (girardGourSigma c)=block (c/2) 0 (1-c) (c/2) (c/2) := by
  have hs : Real.sqrt 2 ^ 2=2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  have hv : (Real.sqrt 2:ℂ)⁻¹ * (Real.sqrt 2:ℂ)⁻¹ = (1:ℂ)/2 := by
    rw [←_root_.mul_inv_rev,←pow_two,←Complex.ofReal_pow,hs]
    norm_num
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [girardGourPartialTranspose,girardGourSigma,block,vec4,Matrix.vecMulVec_apply,
      Complex.ofReal_div,Complex.ofReal_sub,←mul_assoc] <;>
    rw [mul_assoc,hv] <;> ring

noncomputable def evenProject (a b : ℝ) : GirardGourTwoQubitMatrix := project a 0 0 b
noncomputable def oddProject (a b : ℝ) : GirardGourTwoQubitMatrix := project 0 a b 0

lemma even_odd_mul (a b c d : ℝ) : evenProject a b * oddProject c d=0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [evenProject,oddProject,project,vec4,Matrix.vecMulVec_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

lemma odd_project_orth (a b : ℝ) : oddProject a b * oddProject b (-a)=0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [oddProject,project,vec4,Matrix.vecMulVec_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

lemma odd_pt_split (a b r : ℝ) (ha : 0≤a) (hb : 0≤b) (hr : 0≤r) :
    let P := ((r*a^2:ℝ):ℂ) • oddProject 1 0 + ((r*b^2:ℝ):ℂ) • oddProject 0 1 +
      ((r*a*b/2:ℝ):ℂ) • evenProject 1 (-1)
    let N := ((r*a*b/2:ℝ):ℂ) • evenProject 1 1
    girardGourPartialTranspose ((r:ℂ) • oddProject a (-b)) = P-N ∧ P*N=0 ∧ 0≤P ∧ 0≤N := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [girardGourPartialTranspose,oddProject,evenProject,project,vec4,Matrix.vecMulVec_apply,
        Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div] <;> try ring <;> simp
  · ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [oddProject,evenProject,project,vec4,Matrix.vecMulVec_apply,Matrix.mul_apply,
        Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring
  · apply Matrix.nonneg_iff_posSemidef.mpr
    exact ((project_psd _ _ _ _ _ (by positivity)).add (project_psd _ _ _ _ _ (by positivity))).add
      (project_psd _ _ _ _ _ (by positivity))
  · exact Matrix.nonneg_iff_posSemidef.mpr (project_psd _ _ _ _ _ (by positivity))

lemma odd_pt_neg_trace (a b r : ℝ) (ha : 0≤a) (hb : 0≤b) (hr : 0≤r) :
    ((girardGourPartialTranspose ((r:ℂ) • oddProject a (-b)))⁻).trace.re = r*a*b := by
  obtain ⟨hs,ho,hP,hN⟩ := odd_pt_split a b r ha hb hr
  rw [(CFC.posPart_negPart_unique hs ho hP hN).2]
  simp [evenProject,project,vec4,Matrix.vecMulVec_apply,Matrix.trace,
    Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re]

end BinegativityStudy

namespace BinegativityStudy

lemma inverse_expectation_lower_bound
    (a b t l X Y Z W R : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hl : 0 < l)
    (hab : a*b=t^2) (hlt : l<t)
    (hX : 0≤X) (hY : 0≤Y) (hZ : 0≤Z) (hW : 0≤W)
    (hsum : X^2+Y^2+Z^2+W^2=1) (hprod : X*Y=Z*W) (hR : -Z*W≤R) :
    -(l/(t^2-l^2)) ≤ X^2/(a+l)+Y^2/(b+l)+(l*(Z^2+W^2)-2*t*R)/(l^2-t^2) := by
  let D := t^2-l^2
  have hD : 0<D := by dsimp [D]; nlinarith
  let A := a*(b+l)/(a+l)
  let B := b*(a+l)/(b+l)
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hAB : A*B=t^2 := by
    calc
      A*B = a*b := by dsimp [A,B]; field_simp
      _ = t^2 := hab
  have hgap : 0≤A*X^2+B*Y^2-2*t*X*Y := by
    have hp : 0≤(A*X-t*Y)^2/A := by positivity
    have he : (A*X-t*Y)^2/A=A*X^2+B*Y^2-2*t*X*Y := by
      field_simp
      linear_combination -Y^2*hAB
    rwa [he] at hp
  have hAeq : D/(a+l)+l=A := by
    dsimp [D,A]
    field_simp
    linear_combination -hab
  have hBeq : D/(b+l)+l=B := by
    dsimp [D,B]
    field_simp
    linear_combination -hab
  have hval : D*(X^2/(a+l)+Y^2/(b+l)+(l*(Z^2+W^2)-2*t*R)/(l^2-t^2)+l/D) =
      (D/(a+l)+l)*X^2+(D/(b+l)+l)*Y^2+2*t*R := by
    have hs : l^2-t^2 = -D := by dsimp [D]; ring
    rw [hs]
    have hcalc : D * ((l*(Z^2+W^2)-2*t*R)/(-D)+l/D) = l*(X^2+Y^2)+2*t*R := by
      field_simp [hD.ne']
      linear_combination -l*hsum
    calc
      _ = D*(X^2/(a+l))+D*(Y^2/(b+l))+D*((l*(Z^2+W^2)-2*t*R)/(-D)+l/D) := by ring
      _ = _ := by rw [hcalc]; ring
  rw [hAeq,hBeq] at hval
  apply (le_of_sub_nonneg _)
  rw [sub_neg_eq_add]
  apply nonneg_of_mul_nonneg_right _ hD
  rw [hval]
  have hh : 0≤2*t*(R+X*Y) := by rw [hprod]; exact mul_nonneg (by positivity) (by linarith)
  linarith

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma det_rankOne_update (A B : GirardGourTwoQubitMatrix) (hAB : A*B=1) (v : Q → ℂ) (s : ℝ) :
    (A+(s:ℂ) • vecMulVec v (star v)).det = A.det * (1+(s:ℂ)*(star v ⬝ᵥ B*ᵥv)) := by
  have hdet : IsUnit A.det := by
    have hh : A.det * B.det=1 := by rw [←Matrix.det_mul,hAB,Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ hh
  have hBinv : A⁻¹=B := by
    calc
      A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A*B) := by rw [hAB]
      _ = B := by rw [Matrix.nonsing_inv_mul_cancel_left A B hdet]
  let u : Q → ℂ := (s:ℂ) • v
  have hEq : replicateCol Unit u * replicateRow Unit (star v)=(s:ℂ) • vecMulVec v (star v) := by
    ext i j
    simp [Matrix.mul_apply,u,vecMulVec_apply,mul_assoc]
  rw [←hEq,Matrix.det_add_replicateCol_mul_replicateRow hdet,hBinv]
  congr 1
  rw [Matrix.det_unique]
  simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,u,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
  rw [Finset.sum_comm]

lemma inverse_block (a b t l : ℝ) (ha : 0<a) (hb : 0<b) (hl : 0<l) (ht : l<t) :
    block (a+l) l l (b+l) t * block (1/(a+l)) (l/(l^2-t^2)) (l/(l^2-t^2)) (1/(b+l)) (-t/(l^2-t^2))=1 := by
  have hab : (a:ℂ)+(l:ℂ)≠0 := by exact_mod_cast (show a+l≠0 by positivity)
  have hbb : (b:ℂ)+(l:ℂ)≠0 := by exact_mod_cast (show b+l≠0 by positivity)
  have hden : (l:ℂ)^2-(t:ℂ)^2≠0 := by exact_mod_cast (show l^2-t^2≠0 by nlinarith)
  ext ⟨i,j⟩ ⟨k,v⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases v <;>
    simp [block,vec4,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    field_simp [hab,hbb,hden] <;> ring

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma det_block (a b c d e : ℝ) : (block a b c d e).det = ((a*d*(b*c-e^2):ℝ):ℂ) := by
  let E : Q ≃ Fin 4 := finProdFinEquiv
  rw [←Matrix.det_reindex_self E]
  have hp : Matrix.reindex E E (block a b c d e) = !![(a:ℂ),0,0,0;0,(b:ℂ),(e:ℂ),0;0,(e:ℂ),(c:ℂ),0;0,0,0,(d:ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hp,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Matrix.submatrix_apply] <;> push_cast <;> ring

lemma block_expectation (a b c d e : ℝ) (v : Q → ℂ) :
    (star v ⬝ᵥ (block a b c d e)*ᵥv).re =
      a*‖v (0,0)‖^2+b*‖v (0,1)‖^2+c*‖v (1,0)‖^2+d*‖v (1,1)‖^2+
      2*e*(star (v (0,1))*v (1,0)).re := by
  simp [dotProduct,Matrix.mulVec,block,vec4,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.normSq_eq_norm_sq,←Complex.sq_norm]
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

lemma norm_re_lower (z w : ℂ) : -‖z‖*‖w‖ ≤ (star z*w).re := by
  have h := Complex.abs_re_le_norm (star z*w)
  rw [norm_mul,norm_star] at h
  nlinarith [abs_le.mp h]

lemma shifted_rank_one_det (a b t l s : ℝ) (v : Q → ℂ)
    (ha : 0<a) (hb : 0<b) (hl : 0<l) (ht : l<t) (hab : a*b=t^2)
    (hs : 0<s) (hlrel : t^2-l^2=s*l) (hv : ∑ i,‖v i‖^2=1)
    (hprod : v (0,0)*v (1,1)=v (0,1)*v (1,0)) :
    ((block (a+l) l l (b+l) t+(s:ℂ) • vecMulVec v (star v)).det).re≤0 := by
  let A := block (a+l) l l (b+l) t
  let B := block (1/(a+l)) (l/(l^2-t^2)) (l/(l^2-t^2)) (1/(b+l)) (-t/(l^2-t^2))
  have hAB : A*B=1 := inverse_block a b t l ha hb hl ht
  have hN : ‖v (0,0)‖^2+‖v (1,1)‖^2+‖v (0,1)‖^2+‖v (1,0)‖^2=1 := by
    simp [Fintype.sum_prod_type,Fin.sum_univ_two] at hv
    linarith
  have hp : ‖v (0,0)‖*‖v (1,1)‖=‖v (0,1)‖*‖v (1,0)‖ := by
    simpa only [norm_mul] using congrArg norm hprod
  have hE := inverse_expectation_lower_bound a b t l ‖v (0,0)‖ ‖v (1,1)‖ ‖v (0,1)‖ ‖v (1,0)‖
    (star (v (0,1))*v (1,0)).re ha hb (hl.trans ht) hl hab ht
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hN hp (norm_re_lower _ _)
  have hF : -1/s ≤ (star v ⬝ᵥ B*ᵥv).re := by
    unfold B
    rw [block_expectation]
    have hident : -(l/(t^2-l^2)) = -1/s := by rw [hlrel]; field_simp
    rw [←hident]
    convert hE using 1
    ring
  change ((A+(s:ℂ) • vecMulVec v (star v)).det).re≤0
  rw [det_rankOne_update A B hAB]
  unfold A
  rw [det_block]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.one_re,zero_mul,sub_zero]
  apply mul_nonpos_of_nonpos_of_nonneg
  · have hneg : l^2-t^2≤0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa [pow_two] using hneg)
  · have := mul_le_mul_of_nonneg_left hF hs.le
    have h : s*(-1/s)= -1 := by field_simp
    rw [h] at this
    linarith

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma trace_neg_eigen (A : GirardGourTwoQubitMatrix) (hA : A.IsHermitian) :
    (A⁻).trace.re = ∑ i, max 0 (-hA.eigenvalues i) := by
  rw [CFC.negPart_def,cfcₙ_eq_cfc,hA.cfc_eq,Matrix.IsHermitian.cfc]
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
  simp [Function.comp_def,Complex.re_sum,negPart_def,max_comm]

lemma shift_diagonal (A : GirardGourTwoQubitMatrix) (hA : A.IsHermitian) (l : ℝ) :
    (A+(l:ℂ) • 1).det=(∏ i,(hA.eigenvalues i+l:ℝ)) := by
  let U := hA.eigenvectorUnitary
  have hA' := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hA'
  have hUU : (U:Matrix Q Q ℂ)*star (U:Matrix Q Q ℂ)=1 := by
    exact Unitary.coe_mul_star_self U
  have hU : (star (U:Matrix Q Q ℂ))*(U:Matrix Q Q ℂ)=1 := by
    exact Unitary.coe_star_mul_self U
  have h1 : (U:Matrix Q Q ℂ)*((l:ℂ) • 1)*star (U:Matrix Q Q ℂ)=(l:ℂ) • 1 := by
    rw [mul_smul_comm,smul_mul_assoc,Matrix.mul_one,hUU]
  have h : A+(l:ℂ) • 1=(U:Matrix Q Q ℂ)*
      diagonal (fun i => ((hA.eigenvalues i+l:ℝ):ℂ))*star (U:Matrix Q Q ℂ) := by
    have hd : diagonal (fun i => ((hA.eigenvalues i+l:ℝ):ℂ))=
        diagonal (fun i => (hA.eigenvalues i:ℂ))+ (l:ℂ) • 1 := by
      ext i j
      by_cases hij:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
    rw [hd,Matrix.mul_add,Matrix.add_mul,h1]
    exact congrArg (fun M : Matrix Q Q ℂ => M+(l:ℂ) • 1) hA'
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  have hd : (U:Matrix Q Q ℂ).det*(star (U:Matrix Q Q ℂ)).det=1 := by
    rw [←Matrix.det_mul,hUU,Matrix.det_one]
  rw [mul_comm (U:Matrix Q Q ℂ).det, mul_assoc,hd,mul_one]
  exact (Complex.ofReal_prod _ _).symm

lemma trace_neg_ge_of_shift_det (A : GirardGourTwoQubitMatrix) (hA : A.IsHermitian) (l : ℝ)
    (_hpos : 0<l) (hdet : ((A+(l:ℂ) • 1).det).re≤0) : l≤(A⁻).trace.re := by
  have hex : ∃ i, hA.eigenvalues i+l≤0 := by
    by_contra! h
    rw [shift_diagonal A hA] at hdet
    simp only [Complex.ofReal_re] at hdet
    exact (not_lt_of_ge hdet) (Finset.prod_pos fun i _ => h i)
  obtain ⟨i,hi⟩ := hex
  rw [trace_neg_eigen A hA]
  calc
    l ≤ max 0 (-hA.eigenvalues i) := le_trans (by linarith) (le_max_right _ _)
    _ ≤ ∑ j,max 0 (-hA.eigenvalues j) := Finset.single_le_sum (f := fun j => max 0 (-hA.eigenvalues j)) (fun j _ => le_max_left _ _) (Finset.mem_univ i)

end BinegativityStudy

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
namespace BinegativityStudy

lemma block_hermitian (a b c d e : ℝ) : (block a b c d e).IsHermitian := by
  unfold Matrix.IsHermitian
  ext ⟨i,j⟩ ⟨k,v⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases v <;> simp [block,vec4,Matrix.conjTranspose_apply]

lemma scalar_root (t s : ℝ) (ht : 0<t) (hs : 0<s) :
    let l := (Real.sqrt (s^2+4*t^2)-s)/2
    0<l ∧ l<t ∧ t^2-l^2=s*l := by
  dsimp only
  have hD : 0 ≤ s^2+4*t^2 := by positivity
  have hroot := Real.sq_sqrt hD
  have hpos : s<Real.sqrt (s^2+4*t^2) := by
    apply (Real.lt_sqrt hs.le).mpr
    nlinarith
  have hlt : Real.sqrt (s^2+4*t^2)<s+2*t := by
    apply (Real.sqrt_lt hD (by positivity)).mpr
    nlinarith
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith

lemma even_odd_block_shift (a b t l : ℝ) :
    block a 0 0 b t+(l:ℂ) • 1=block (a+l) l l (b+l) t := by
  ext ⟨i,j⟩ ⟨k,v⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases v <;> simp [block,vec4]

lemma canonical_rank_two (a b t s : ℝ) (v : Q → ℂ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s) (hab : a*b=t^2)
    (hv : ∑ i,‖v i‖^2=1) (hprod : v (0,0)*v (1,1)=v (0,1)*v (1,0)) :
    Real.sqrt (s^2+4*t^2)-s  ≤  2*((block a 0 0 b t+(s:ℂ) • vecMulVec v (star v))⁻).trace.re := by
  let M := block a 0 0 b t+(s:ℂ) • vecMulVec v (star v)
  have hM : M.IsHermitian := (block_hermitian _ _ _ _ _).add ((Matrix.posSemidef_vecMulVec_self_star v).smul (Complex.zero_le_real.mpr hs)).isHermitian
  by_cases ht0:t=0
  · rw [ht0,zero_pow (by decide),mul_zero,add_zero,Real.sqrt_sq hs,sub_self]
    exact mul_nonneg (by norm_num) (by simpa using ((Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg (block a 0 0 b 0+(s:ℂ) • vecMulVec v (star v)))).trace_nonneg).1)
  have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
  have ha' : 0<a := by by_contra! h; have hz : a=0 := le_antisymm h ha; rw [hz,zero_mul] at hab; nlinarith
  have hb' : 0<b := by by_contra! h; have hz : b=0 := le_antisymm h hb; rw [hz,mul_zero] at hab; nlinarith
  by_cases hs0:s=0
  · have hdet : ((M+(t:ℂ) • 1).det).re ≤ 0 := by
      rw [show M=block a 0 0 b t by simp [M,hs0],even_odd_block_shift,det_block]
      simp [pow_two]
    have hneg := trace_neg_ge_of_shift_det M hM t ht' hdet
    have hroot : Real.sqrt (s^2+4*t^2)-s=2*t := by
      rw [hs0]
      have h : (0:ℝ)^2+4*t^2=(2*t)^2 := by ring
      rw [h,Real.sqrt_sq (by positivity),sub_zero]
    rw [hroot]
    linarith
  · have hs' : 0<s := lt_of_le_of_ne hs (Ne.symm hs0)
    let l := (Real.sqrt (s^2+4*t^2)-s)/2
    obtain ⟨hl,hlt,hlrel⟩ : 0<l ∧ l<t ∧ t^2-l^2=s*l := scalar_root t s ht' hs'
    have hdet : ((M+(l:ℂ) • 1).det).re ≤ 0 := by
      have h : M+(l:ℂ) • 1=block (a+l) l l (b+l) t+(s:ℂ) • vecMulVec v (star v) := by
        unfold M
        rw [add_right_comm,even_odd_block_shift]
      rw [h]
      exact shifted_rank_one_det a b t l s v ha' hb' hl hlt hab hs' hlrel hv hprod
    have hn := trace_neg_ge_of_shift_det M hM l hl hdet
    change Real.sqrt (s^2+4*t^2)-s ≤ 2*(M⁻).trace.re
    dsimp [l] at hn
    linarith

end BinegativityStudy
