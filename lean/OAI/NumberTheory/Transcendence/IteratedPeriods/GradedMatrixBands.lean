module

public import OAI.Analysis.MatrixBoosts
public import OAI.LinearAlgebra.FrobeniusNormSq
import OAI.Analysis.BlockShear
import OAI.LinearAlgebra.MatrixBlockFibers
import OAI.LinearAlgebra.SquareSingularValueDecomposition

/-!
# Disjoint bands of graded raising matrices

Every matrix raising degree by one splits by the parity of the source
degree. The resulting disjoint bands reduce to pairs of consecutive
degrees by graded unitary changes of basis and padding.
-/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix OAI.Analysis OAI.Analysis.MatrixNorm OAI.LinearAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {d : ℕ}

/-- A test on a graded matrix. -/
abbrev GradedMatrixTest (d : ℕ) :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (ι → Fin (d+1)) → Matrix ι ι ℂ → Prop

/-- Rules for certifying disjoint bands via dimer tests. -/
structure GradedTestClosed (P : GradedMatrixTest d) : Prop where
  dimer : ∀ j : Fin d, ∀ r : ℝ, 0 ≤ r → P ![j.succ,j.castSucc] (r • raisingMatrix₂)
  zero : ∀ {ι} [Fintype ι] [DecidableEq ι] (g : ι → Fin (d+1)), P g 0
  rotate : ∀ {ι} [Fintype ι] [DecidableEq ι] {g : ι → Fin (d+1)} {A B U : Matrix ι ι ℂ},
    InversePair U Uᴴ → (∀ i j, g i ≠ g j → U i j = 0) → U * A = B * U → P g A → P g B
  blocks : ∀ {ι} [Fintype ι] [DecidableEq ι] {κ : ι → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {g : Sigma κ → Fin (d+1)} {A : ∀ i, Matrix (κ i) (κ i) ℂ},
    (∀ i, P (fun j => g ⟨i,j⟩) (A i)) → P g (blockDiagonal' A)
  transport : ∀ {ι κ} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {g : ι → Fin (d+1)} {A : Matrix ι ι ℂ} (e : κ ≃ ι),
    P (fun j => g (e j)) (A.submatrix e e) → P g A
  unpad : ∀ {ι} [Fintype ι] [DecidableEq ι] {g h : ι → Fin (d+1)} {A : Matrix ι ι ℂ},
    P (Sum.elim g h) (fromBlocks A 0 0 0) → P g A

namespace GradedTestClosed

variable {P : GradedMatrixTest d} (C : GradedTestClosed P)
include C

private def two (ι : Type) (j : Fin d) : ι ⊕ ι → Fin (d+1) :=
  Sum.elim (fun _ => j.succ) (fun _ => j.castSucc)

private lemma square_diag (j : Fin d) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    P (two ι j) (fromBlocks 0 (diagonal (fun i => (r i : ℂ))) 0 0) := by
  let e : (Σ _ : ι, Fin 2) ≃ ι ⊕ ι :=
    (Equiv.sigmaEquivProd ι (Fin 2)).trans
      ((Equiv.prodComm _ _).trans (OAI.Analysis.BlockShear.blockIndexEquiv ι))
  apply C.transport e
  have e0 (i) : e ⟨i,0⟩ = .inl i := rfl
  have e1 (i) : e ⟨i,1⟩ = .inr i := rfl
  have h : (fromBlocks 0 (diagonal (fun i => (r i : ℂ))) 0 0).submatrix e e =
      blockDiagonal' (fun i => r i • raisingMatrix₂) := by
    ext ⟨i,k⟩ ⟨i',k'⟩
    rw [submatrix_apply]
    by_cases hi : i = i'
    · subst i'
      rw [blockDiagonal'_apply_eq]
      fin_cases k <;> fin_cases k' <;> simp [e0, e1, raisingMatrix₂, Complex.real_smul]
    rw [blockDiagonal'_apply_ne _ _ _ hi]
    fin_cases k <;> fin_cases k' <;> simp [e0, e1, hi]
  rw [h]
  apply C.blocks
  intro i
  rw [show (fun k => two ι j (e ⟨i,k⟩)) = ![j.succ,j.castSucc] by
    funext k; fin_cases k <;> rfl]
  exact C.dimer j _ (hr i)

private lemma square (j : Fin d) (A : Matrix ι ι ℂ) :
    P (two ι j) (fromBlocks 0 A 0 0) := by
  obtain ⟨U,V,r,hU,hV,hr,eq⟩ := exists_square_svd A
  refine C.rotate (U := fromBlocks U 0 0 V) ?_ ?_ ?_ (C.square_diag j r hr)
  · rw [fromBlocks_conjTranspose, conjTranspose_zero]
    exact hU.fromBlocks hV
  · rintro (_|_) (_|_) <;> simp [two]
  · simp [fromBlocks_multiply, eq]

/-- One-band support. Pad each low wire with an idle high wire
and vice versa to get a square band. -/
lemma band {g : ι → Fin (d+1)} {A : Matrix ι ι ℂ}
    (j : Fin d) (hg : ∀ i, g i = j.succ ∨ g i = j.castSucc)
    (ha : ∀ i k, A i k ≠ 0 → g i = j.succ ∧ g k = j.castSucc) :
    P g A := by
  let high (i : ι) := g i = j.succ
  let h i := if high i then j.castSucc else j.succ
  let f : ι ⊕ ι → ι ⊕ ι := Sum.elim
    (fun i => if high i then .inl i else .inr i)
    (fun i => if high i then .inr i else .inl i)
  have hf : Function.Involutive f := by
    rintro (i|i) <;> by_cases hi : high i <;> simp [f,hi]
  have ne : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  have grad : (fun s => Sum.elim g h (f s)) = two ι j := by
    funext s
    rcases s with i|i <;> rcases hg i with hi|hi <;> simp [f,h,high,hi,two,ne]
  let X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks A 0 0 0
  let B := X.submatrix f f
  have hx (i k) (n : X i k ≠ 0) :
      Sum.elim g h i = j.succ ∧ Sum.elim g h k = j.castSucc := by
    rcases i with i|i <;> rcases k with k|k
    · exact ha i k n
    all_goals exact (n rfl).elim
  have hb (i k) (n : B i k ≠ 0) : two ι j i = j.succ ∧ two ι j k = j.castSucc := by
    rw [← grad]
    exact hx _ _ n
  have eq : B = fromBlocks 0 (B.submatrix Sum.inl Sum.inr) 0 0 := by
    ext (i|i) (k|k)
    · exact by_contra fun n => ne.symm (hb _ _ n).2
    · rfl
    · exact by_contra fun n => ne (hb _ _ n).1
    · exact by_contra fun n => ne (hb _ _ n).1
  apply C.unpad (h := h)
  apply C.transport hf.toPerm
  change P (fun s => Sum.elim g h (f s)) B
  rw [grad,eq]
  exact C.square j _

private lemma one {g : ι → Fin (d+1)} {A : Matrix ι ι ℂ}
    (span : ∀ i k, (g i).val ≤ (g k).val + 1)
    (ha : ∀ i k, A i k ≠ 0 → (g i).val = (g k).val + 1) :
    P g A := by
  by_cases h : ∃ i k, A i k ≠ 0
  · obtain ⟨i,k,hik⟩ := h
    have e := ha i k hik
    apply C.band ⟨(g k).val, by omega⟩
    · intro l
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      have := span i l; have := span l k; omega
    · intro s t hst
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      have := span s k; have := span i t; have := ha s t hst; omega
  push Not at h
  rw [show A = 0 from Matrix.ext h]
  exact C.zero _

/-- Certify any matrix with disjoint-band support along the ladder,
i.e., raising degree by one with all sources of the same parity. -/
theorem bands {g : ι → Fin (d+1)} {A : Matrix ι ι ℂ} (p : ℕ) (hp : p ≤ 1)
    (ha : ∀ i k, A i k ≠ 0 → (g i).val = (g k).val + 1 ∧ (g k).val % 2 = p) :
    P g A := by
  let f (i) : Fin (d+1) := ⟨((g i).val + p)/2, by omega⟩
  have h i k (hne : f i ≠ f k) : A i k = 0 := by
    by_contra n
    have := ha i k n
    apply hne; simp only [Fin.ext_iff,f]; omega
  apply C.transport (Equiv.sigmaFiberEquiv f)
  rw [submatrix_sigmaFiberEquiv_eq_blockDiagonal A f h]
  apply C.blocks
  intro j
  change P (fun i : {i // f i = j} => g i.val) _
  apply C.one
  · intro i k
    have e : f i.val = f k.val := i.property.trans k.property.symm
    simp only [Fin.ext_iff,f] at e
    omega
  · exact fun i k n => (ha i k n).1

end GradedTestClosed

section

open scoped Matrix.Norms.Frobenius

lemma frobeniusNormSq_raisingMatrix₂ (r : ℝ) : frobeniusNormSq (r • raisingMatrix₂) = r^2 := by
  simp [frobeniusNormSq_entries, Fin.sum_univ_two, raisingMatrix₂, Complex.real_smul]

/-- Matrix relationships for covariance splitting by source parity. -/
structure ParityDecomposition (g : ι → Fin (d+1)) (A B : Matrix ι ι ℂ) : Prop where
  add_frobeniusNormSq : frobeniusNormSq A + frobeniusNormSq B = frobeniusNormSq (A+B)
  trace_left : A.trace = 0
  trace_right : B.trace = 0
  quarter : let U := diagonal (fun i => Complex.I ^ (g i).val)
            U * (A+B) = (Complex.I • (A+B)) * U
  flip : let U := diagonal (fun i => (-1 : ℂ) ^ ((g i).val / 2))
         U * (A+B) = (A-B) * U

theorem GradedTestClosed.exists_parityDecomposition {P : GradedMatrixTest d} (C : GradedTestClosed P)
    {g : ι → Fin (d+1)} {M : Matrix ι ι ℂ}
    (h : ∀ i k, M i k ≠ 0 → (g i).val = (g k).val + 1) :
    ∃ A B, M = A + B ∧ P g A ∧ P g B ∧ ParityDecomposition g A B := by
  let side (p : ℕ) : Matrix ι ι ℂ := .of fun i k => if (g k).val % 2 = p then M i k else 0
  have hs p i k (hn : side p i k ≠ 0) :
      (g i).val = (g k).val + 1 ∧ (g k).val % 2 = p := by
    simp [side] at hn
    exact ⟨h _ _ hn.2, hn.1⟩
  have tr (p) : (side p).trace = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra n
    have := hs p i i n
    omega
  have he : side 0 + side 1 = M := by
    ext i k
    rcases Nat.mod_two_eq_zero_or_one (g k).val with e|e <;> simp [side,e]
  refine ⟨_,_,he.symm, C.bands 0 (by decide) (hs 0), C.bands 1 le_rfl (hs 1),
    ⟨?_,tr _,tr _,?_,?_⟩⟩
  · simp only [he, frobeniusNormSq_entries, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (g k).val with e|e <;> simp [side,e]
  · dsimp only
    rw [he]
    ext i k
    rw [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases n : M i k = 0
    · simp [n]
    rw [h i k n, pow_succ]; ring
  · dsimp only
    rw [he]
    ext i k
    rw [diagonal_mul, mul_diagonal, Matrix.sub_apply]
    by_cases n : M i k = 0
    · simp [n,side]
    have hi := h i k n
    rcases Nat.mod_two_eq_zero_or_one (g k).val with e|e
    · simp [side, e, show (g i).val/2 = (g k).val/2 by omega, mul_comm]
    · simp [side, e, show (g i).val/2 = (g k).val/2+1 by omega, pow_succ, mul_comm]

end

end OAI.NumberTheory.Transcendence.IteratedPeriods
