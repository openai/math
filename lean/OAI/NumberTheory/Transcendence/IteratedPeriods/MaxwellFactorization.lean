module

public import OAI.Analysis.MatrixBoosts
public import OAI.Analysis.MatrixNorm.InversePair
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Maxwell
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MicrostateProducts
import OAI.Analysis.BlockShear
import OAI.LinearAlgebra.MatrixBlockFibers
import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT

/-!
# Factorization of Maxwell states

A Maxwell state fixed by negation on one group of coordinates splits as
the tensor product of its two projections. The two-point Fourier transform
turns diagonal sign symmetry into a partial swap of the two copies of
the state. Independent diagonal phases and block-diagonal unitary
actions then give factorization and invariance results for scalar tensors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis OAI.Analysis.MatrixNorm OAI.LinearAlgebra Schanuel
open Microstates Matrix
open scoped Kronecker

variable {d : Microstates} [StateSpace.Facts] [Ready] [GLAction]

section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Invariance under a diagonal unitary. -/
structure FixedByDiagonalUnitary (x : d.Pad ι) (f : ι → ℂ) : Prop where
  norm_eq (i : ι) : ‖f i‖ = 1
  eq : d.gl (diagonal f) x = x

namespace FixedByDiagonalUnitary

variable {x : d.Pad ι} {f g : ι → ℂ}

omit [StateSpace.Facts] [Ready] [GLAction] in
lemma inverts_of_norm (hf : ∀ i, ‖f i‖ = 1) :
    InversePair (diagonal f) (diagonal f)ᴴ := by
  apply InversePair.of_right
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]

omit [GLAction] in
lemma inverts (h : FixedByDiagonalUnitary x f) :
    InversePair (diagonal f) (diagonal f)ᴴ :=
  inverts_of_norm h.norm_eq

omit [GLAction] in
lemma congr (h : FixedByDiagonalUnitary x f) (he : ∀ i, f i = g i) : FixedByDiagonalUnitary x g :=
  (funext he : f = g) ▸ h

lemma one (x : d.Pad ι) : FixedByDiagonalUnitary x (fun _ => 1) :=
  ⟨fun _ => norm_one, by rw [diagonal_one, d.gl_one]⟩

lemma mul (h : FixedByDiagonalUnitary x f) (k : FixedByDiagonalUnitary x g) :
    FixedByDiagonalUnitary x (fun i => f i * g i) :=
  ⟨fun i => by rw [norm_mul, h.norm_eq, k.norm_eq, mul_one],
    by rw [← diagonal_mul_diagonal, d.gl_mul h.inverts k.inverts, k.eq, h.eq]⟩

lemma tensor (h : FixedByDiagonalUnitary x f) {y : d.Pad κ} {g : κ → ℂ} (k : FixedByDiagonalUnitary y g) :
    FixedByDiagonalUnitary (d.tensor x y) (Sum.elim f g) where
  norm_eq
    | .inl i => h.norm_eq i
    | .inr j => k.norm_eq j
  eq := by rw [← fromBlocks_diagonal, d.gl_tensor h.inverts k.inverts, h.eq, k.eq]

lemma reindex (h : FixedByDiagonalUnitary x f) (e : ι ≃ κ) :
    FixedByDiagonalUnitary (d.reindex e x) (fun j => f (e.symm j)) where
  norm_eq j := h.norm_eq _
  eq := by
    rw [d.gl_reindex_of_entries h.inverts e, h.eq]
    intro i j
    simp [diagonal_apply]

lemma scalar (hx : Maxwell x) {z : ℂ} (hz : ‖z‖ = 1) :
    FixedByDiagonalUnitary x (fun _ => z) := by
  refine ⟨fun _ => hz, ?_⟩
  change d.gl (algebraMap ℂ (Matrix ι ι ℂ) z) x = x
  rw [Algebra.algebraMap_eq_smul_one]
  exact hx.phase (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Circle)

lemma tensorScalars {xs : ι → d.Pad Unit} (hx : ∀ i, Maxwell (xs i))
    (hf : ∀ i, ‖f i‖ = 1) :
    FixedByDiagonalUnitary (d.tensorScalars xs) f := by
  have hn (i) : f i ≠ 0 := norm_ne_zero_iff.mp ((hf i).symm ▸ one_ne_zero)
  refine ⟨hf, ?_⟩
  rw [d.gl_tensorScalars hn]
  exact congrArg d.tensorScalars (funext fun i => (hx i).phase ⟨f i, mem_sphere_zero_iff_norm.2 (hf i)⟩)

end FixedByDiagonalUnitary

end

section Reflection

open Window BlockShear

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [StateSpace.Facts] [Ready] [GLAction] in
private lemma conjugate_shift (k : ι → Fin 2) (s : Equiv.Perm (Fin 2 × ι))
    (hs : ∀ a i, s.symm (a,i) = (a-k i,i)) :
    s.pmat ℂ * (dft 2 ⊗ₖ (1 : Matrix ι ι ℂ)) =
      (dft 2 ⊗ₖ (1 : Matrix ι ι ℂ)) *
        diagonal (fun p => (sample p.1 : ℂ) ^ (k p.2).val) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Equiv.pmat_mul, mul_diagonal]
  by_cases h : i = j
  · subst j
    simpa only [submatrix_apply, hs, id_eq, kroneckerMap_apply, Matrix.one_apply_eq,
      mul_one] using (dft_mul_pow a b (k i)).symm
  · simp [hs, kroneckerMap_apply, h]

omit [StateSpace.Facts] [Ready] [GLAction] in
private lemma sample_zero : (sample (0 : Fin 2) : ℂ) = 1 := by simp [coe_sample]

omit [StateSpace.Facts] [Ready] [GLAction] in
private lemma sample_one : (sample (1 : Fin 2) : ℂ) = -1 := by
  rw [coe_sample]
  norm_num
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

/-- Splitting criterion by Maxwell symmetry and a single sign. -/
lemma FixedByDiagonalUnitary.split {x : d.Pad (ι ⊕ κ)}
    (h : FixedByDiagonalUnitary x (Sum.elim (fun _ => -1) (fun _ => 1))) (hx : Maxwell x) :
    x = d.tensor (d.splitGrade x).1 (d.splitGrade x).2 := by
  let W := d.tensorRows fun _ : Fin 2 => x
  let e := blockIndexEquiv (ι ⊕ κ)
  have he : d.reindex e W = d.tensor x x := by
    apply d.address_injective
    simp only [W, address_reindex, address_tensor, address_tensorRows, Fin.prod_univ_two]
    rfl
  let k : ι ⊕ κ → Fin 2 := Sum.elim (fun _ => 1) (fun _ => 0)
  have hd : FixedByDiagonalUnitary W (fun p => (sample p.1 : ℂ) ^ (k p.2).val) := by
    rw [← d.reindex_symm e W, he]
    apply (((FixedByDiagonalUnitary.one x).tensor h).reindex e.symm).congr
    rintro ⟨a,i⟩
    change _ = (sample a : ℂ) ^ (k i).val
    rcases show a = 0 ∨ a = 1 by omega with ha|ha <;> rw [ha]
    · rw [sample_zero, one_pow]; rfl
    rw [sample_one]
    cases i
    · exact (pow_one _).symm
    · exact (pow_zero _).symm
  let s := e.trans ((swapLeft ι κ).trans e.symm)
  have hs : ∀ a i, s.symm (a,i) = (a-k i,i) := by
    intro a i
    fin_cases a <;> cases i <;> rfl
  have hF : InversePair (dft 2) (dft 2)ᴴ := ⟨dft_mul_conjTranspose _, dft_conjTranspose_mul _⟩
  have hW : d.gl (dft 2 ⊗ₖ 1) W = W := hx.fixed hF
  have swap : d.reindex s W = W := by
    rw [← d.gl_pmat]
    conv_lhs => rw [← hW]
    rw [← d.gl_mul (InversePair.pmat s) (hF.kronecker InversePair.one), conjugate_shift k s hs,
      d.gl_mul (hF.kronecker InversePair.one) hd.inverts, hd.eq, hW]
  refine d.split_of_swapLeft x ?_
  rw [← he]
  rw [show s = e.trans ((swapLeft ι κ).trans e.symm) from rfl, d.reindex_trans,
    d.reindex_trans] at swap
  apply (d.isometry_reindex e.symm).injective
  rw [swap, d.reindex_symm]

end Reflection

section Quarter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : d.Pad ι}

lemma FixedByDiagonalUnitary.rotate (hx : Maxwell x) (p : ι → Prop) [DecidablePred p]
    (h : FixedByDiagonalUnitary x (fun i => if p i then -1 else 1)) {z : ℂ} (hz : ‖z‖ = 1) :
    FixedByDiagonalUnitary x (fun i => if p i then z else 1) := by
  let e := Equiv.sumCompl p
  let y := d.reindex e.symm x
  have hy := hx.reindex e.symm
  have sign : FixedByDiagonalUnitary y (Sum.elim (fun _ => -1) (fun _ => 1)) := by
    apply (h.reindex e.symm).congr
    rintro (i|i)
    · exact ite_eq_left i.property
    · exact ite_eq_right i.property
  have rot : FixedByDiagonalUnitary y (fun i => if p (e i) then z else 1) := by
    rw [sign.split hy]
    apply ((FixedByDiagonalUnitary.scalar hy.splitGrade.1 hz).tensor (.one _)).congr
    rintro (i|i)
    · exact (ite_eq_left i.property).symm
    · exact (ite_eq_right i.property).symm
  have := rot.reindex e
  dsimp only [y] at this
  simpa only [show d.reindex e (d.reindex e.symm x) = x from d.reindex_symm e.symm x,
    Equiv.apply_symm_apply] using this

/-- A Maxwell state symmetric under powers of `I` is also symmetric
under a sign by degree-halves. -/
lemma FixedByDiagonalUnitary.alternating {j : ι → ℕ}
    (h : FixedByDiagonalUnitary x (fun i => Complex.I ^ j i)) (hx : Maxwell x) :
    FixedByDiagonalUnitary x (fun i => (-1) ^ (j i / 2)) := by
  let p i := j i % 2 = 1
  have sign : FixedByDiagonalUnitary x (fun i => if p i then -1 else 1) := by
    refine (h.mul h).congr fun i => ?_
    rw [← mul_pow, Complex.I_mul_I]
    split
    next hp => exact (Nat.odd_iff.mpr hp).neg_one_pow
    next hp =>
      dsimp [p] at hp
      exact (Nat.even_iff.mpr (show j i % 2 = 0 by omega)).neg_one_pow
  refine (h.mul (sign.rotate hx p (show ‖-Complex.I‖ = 1 by simp))).congr fun i => ?_
  conv_lhs => lhs; rw [← Nat.mod_add_div (j i) 2, add_comm, pow_add, pow_mul,
    Complex.I_sq]
  dsimp [p]
  rcases Nat.mod_two_eq_zero_or_one (j i) with e|e <;>
    simp [e, mul_assoc]

end Quarter

section Pairs

lemma tensorScalars_fixed_diagonalPhases {x : Fin 2 → d.Pad Unit} (hx : ∀ i, Maxwell (x i))
    (a b : Circle) :
    d.gl (diagonalPhases a b).val (d.tensorScalars x) = d.tensorScalars x := by
  rw [val_diagonalPhases]
  refine (FixedByDiagonalUnitary.tensorScalars hx ?_).eq
  intro i
  fin_cases i <;> simp

/-- A two-coordinate Maxwell state fixed by independent phases factors into scalar states. -/
lemma exists_tensorScalars_eq_of_fixed_diagonalPhases {x : d.Pad (Fin 2)} (hx : Maxwell x)
    (h : ∀ a b, d.gl (diagonalPhases a b).val x = x) :
    ∃ y, x = d.tensorScalars y := by
  let e := ((Equiv.prodPUnit (Fin 2)).symm).trans (BlockShear.blockIndexEquiv Unit)
  have sign : FixedByDiagonalUnitary (d.reindex e x) (Sum.elim (fun _ => -1) (fun _ => 1)) := by
    have g : FixedByDiagonalUnitary x ![-1,1] := by
      refine ⟨?_, ?_⟩
      · intro i; fin_cases i <;> simp
      · exact h (⟨-1, mem_sphere_zero_iff_norm.2 (by simp)⟩ : Circle) 1
    exact (g.reindex e).congr fun | .inl _ => rfl | .inr _ => rfl
  let p := d.splitGrade (d.reindex e x)
  have split : d.reindex e x = d.tensor p.1 p.2 := sign.split (hx.reindex e)
  refine ⟨![p.1,p.2], ?_⟩
  apply (d.isometry_reindex e).injective
  rw [split]
  apply d.address_injective
  simp only [address_tensor, address_reindex, address_tensorScalars, Fin.prod_univ_two]
  rfl

lemma maxwell_ladderEdgePair {n : ℕ} {x : Fin (n+1) → d.Pad Unit} (hx : ∀ i, Maxwell (x i))
    (j : Fin n) : Maxwell (ladderEdgePair x j) := by
  refine (maxwell_tensorScalars_iff _).mpr fun i => ?_
  fin_cases i
  · exact hx j.succ
  · exact hx j.castSucc

end Pairs

section Graded

variable {ι κ : Type}

/-- A graded unitary fixes a graded product of Maxwell states. -/
lemma graded_unitary_fixes_tensorScalars [Fintype ι] [DecidableEq ι] [Finite κ]
    (f : ι → κ) {x : κ → d.Pad Unit} (hx : ∀ j, Maxwell (x j))
    {U : Matrix ι ι ℂ} (hu : InversePair U Uᴴ) (h : ∀ i j, f i ≠ f j → U i j = 0) :
    d.gl U (d.tensorScalars fun i => x (f i)) = d.tensorScalars fun i => x (f i) := by
  classical
  let := Fintype.ofFinite κ
  let e := Equiv.sigmaFiberEquiv f
  let A (j : κ) : Matrix {i // f i = j} {i // f i = j} ℂ :=
    U.submatrix Subtype.val Subtype.val
  have he : U.submatrix e e = blockDiagonal' A := submatrix_sigmaFiberEquiv_eq_blockDiagonal U f h
  have hb : InversePair (blockDiagonal' A) (blockDiagonal' A)ᴴ := by
    rw [← he, conjTranspose_submatrix]
    exact hu.submatrix e e
  rw [tensorScalars_fiber _ f, d.gl_reindex_of_entries hb e e, d.gl_tensorFamily (inversePair_conjTranspose_of_blockDiagonal' hb)]
  · refine congrArg (d.reindex e) (congrArg d.tensorFamily (funext fun j => ?_))
    have hxj : (fun i : {i // f i = j} => x (f i)) = fun _ => x j :=
      funext fun i => congrArg x i.property
    rw [hxj]
    exact (hx j).fixed_single (inversePair_conjTranspose_of_blockDiagonal' hb j)
  intro i j
  rw [← he]
  rfl

end Graded

end OAI.NumberTheory.Transcendence.IteratedPeriods
