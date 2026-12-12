module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Kernel
public import Mathlib.Data.List.InsertIdx

/-! # Identity and coefficient extraction

Part of the shifted crossing proof.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickNormalMatrix

/-! # Stabilization of normal products on finite Fock spaces -/

noncomputable section
namespace Fermion

open Finset LaurentPolynomial

private theorem sum_fock_modes {N : ℕ} (S : FockState N) (g : ℕ → LaurentPolynomial ℤ) :
    (∑ r : Fin N, if r.val ∈ S.val then g r.val else 0) = ∑ r ∈ S.val, g r := by
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ if r ∈ S.val then g r else 0), ← Finset.sum_filter]
  congr 1
  exact Finset.filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powerset.mp S.property))

/-- Every finite normal-product matrix element agrees with its unrestricted Laurent polynomial.
This holds for every cutoff containing its input and output, including residual words in
the two expansion orders. -/
theorem normal_matrix_apply (N : ℕ) (l : List FieldLabel) (α β : FockState N) :
    normal (LaurentPolynomial ℤ)
      (creationField N) (annihilationField N)
      l α β = mixedNormal l α.val β.val := by
  change normal (LaurentPolynomial ℤ)
    (fun f ↦ ∑ r : Fin N, creationCoeff f r • creation (LaurentPolynomial ℤ) r)
    (fun f ↦ ∑ r : Fin N, annihilationCoeff f r • annihilation (LaurentPolynomial ℤ) r)
    l α β = _
  induction l generalizing α β with
  | nil => simp only [normal, mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  | cons f l ih =>
    simp only [normal, mixedNormal, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      creation_mul_apply, mul_annihilation_apply, mul_ite, mul_zero, ih, FockState.erase]
    rw [← sum_fock_modes α, ← sum_fock_modes β]
    congr 1
    · apply sum_congr rfl
      intro r _
      simp [mul_assoc]
    · apply sum_congr rfl
      intro r _
      simp [mul_left_comm, mul_comm]

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord (side : Bool) (I : State) : List FieldLabel :=
  (I.sort (· ≤ ·)).map (Prod.mk side)

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix (N : ℕ) (side : Bool) (I : State) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)

/-- The cutoff matrix of a pure block has exactly the mode coefficient in its possible
degree. On setting the first variable to one this becomes a constant Laurent polynomial. -/
theorem fieldMatrix_apply (N : ℕ) (side : Bool) (I : State) (α β : FockState N) :
    fieldMatrix N side I α β =
      C (blockMode I (modeDegree (I.sort (· ≤ ·)) α.val β.val) α.val β.val) *
        T (fieldExponent side (modeDegree (I.sort (· ≤ ·)) α.val β.val)) := by
  rw [fieldMatrix, normal_matrix_apply, fieldWord, mixedNormal_one_variable]
  rfl

end Fermion

end

end

section -- Fermion/WickCommutator

/-! # The finite supercommutator as a single sum over matchings

Reversing the second Wick expansion matches its terms with those of the first.
The unmatched normal matrix entry is common to both terms, leaving the difference
of their scalar kernel products.
-/

noncomputable section
namespace Fermion

/-- An entry of the supercommutator is the sum of its signed matching contributions. -/
theorem supercommutator_apply_eq_sum (N : ℕ) (l r : List FieldLabel) (α β : FockState N) :
    let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
    (n l * n r - (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) • (n r * n l)) α β =
      ∑ p : Matching l r,
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
  have h lr rr : n lr * n rr = wickSum (contractionPolynomial N) n lr rr :=
    finite_normal_mul_normal N lr rr
  have hrev := wickSum_reverse _ _ (creationField_anticommute N) (annihilationField_anticommute N)
    (contractionPolynomial N) r l
  rw [Nat.mul_comm r.length l.length] at hrev
  change (n l * n r - _ • (n r * n l)) α β = _
  rw [h, h, ← hrev]
  simp only [wickSum, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change _ * n p.residual α β - _ * n p.residual α β = _
  rw [← sub_mul, show n p.residual α β = mixedNormal p.residual α.val β.val from normal_matrix_apply ..]

/-- The entrywise matching expansion for the forward block at one and the second
block at the Laurent indeterminate. -/
theorem fieldMatrix_commutator_apply (N : ℕ) (i j : State) (α β : FockState N) :
    (fieldMatrix N false i * fieldMatrix N true j) α β -
        (-1 : LaurentPolynomial ℤ) ^ (i.card * j.card) *
          (fieldMatrix N true j * fieldMatrix N false i) α β =
      ∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  have word_length (s : Bool) (I : State) : (fieldWord s I).length = I.card := by
    simp [fieldWord]
  simpa only [fieldMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, word_length] using
    supercommutator_apply_eq_sum N (fieldWord false i) (fieldWord true j) α β

end Fermion

end

end

section -- Fermion/WickDeterminant

/-! # The full contractions in the fermionic crossing identity

In a complete matching the first field must be contracted. Removing this
field and its partner is precisely the minor occurring in Laplace expansion.
The signs from moving past fields of the left block total a triangular number.
-/

namespace Fermion

open scoped BigOperators

variable {α k : Type*} [CommRing k]

/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def fullContractions (κ : α → α → k) (l r : List α) : k :=
  ∑ p : Matching l r, if p.residual.isEmpty then p.weight κ else 0

theorem fullContractions_cons (κ : α → α → k) (x : α) (l r : List α) :
    fullContractions κ (x :: l) r =
      ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) *
        fullContractions κ l (r.eraseIdx j.val) := by
  unfold fullContractions
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [Matching.residual, Matching.weight, Finset.mul_sum, mul_ite]

private theorem eraseIdx_ofFn {n : ℕ} (r : Fin (n+1) → α) (j : Fin (n+1)) :
    (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (j.succAbove t)) := by
  have hj : j.val < (List.ofFn r).length := by simpa using j.isLt
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt hj, List.length_ofFn, List.length_ofFn]; omega
  · intro i hi hi'
    have hin : i < n := by simpa using hi'
    let t : Fin n := ⟨i,hin⟩
    by_cases h : i < j.val
    · rw [List.getElem_eraseIdx_of_lt hi h]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_castSucc_lt t h).symm
    · rw [List.getElem_eraseIdx_of_ge hi (Nat.le_of_not_gt h)]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_le_castSucc t (Nat.le_of_not_gt h)).symm

private theorem fullContractions_step (κ : α → α → k) {n : ℕ}
    (l r : Fin (n+1) → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      ∑ j : Fin (n+1), ((-1 : k)^n * ((-1 : k)^j.val * κ (l 0) (r j))) *
        fullContractions κ (List.ofFn (fun t ↦ l t.succ)) (List.ofFn (fun t ↦ r (j.succAbove t))) := by
  rw [List.ofFn_succ (f := l), fullContractions_cons]
  apply Fintype.sum_equiv (finCongr (List.length_ofFn (f := r)))
  intro j
  let s : Fin (n+1) := ⟨j.val, by simpa using j.isLt⟩
  simp only [List.length_ofFn, List.getElem_ofFn]
  rw [show (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (s.succAbove t)) from
    eraseIdx_ofFn r s]
  rfl

/-- Complete matchings contribute the determinant of the matrix of pairings,
with one sign for each interchange in interleaving the two blocks. -/
theorem fullContractions_eq_det (κ : α → α → k) (n : ℕ) (l r : Fin n → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      (-1 : k) ^ n.choose 2 * (Matrix.of (fun i j ↦ κ (l i) (r j))).det := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty, Nat.choose_eq_zero_of_lt (by decide : 0 < 2), pow_zero, mul_one]
    change (∑ _ : Unit, (1 : k)) = 1
    simp
  | succ n ih =>
    rw [fullContractions_step, Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, pow_add, Matrix.of_apply]
    rw [show (Matrix.of (fun i j ↦ κ (l i) (r j))).submatrix Fin.succ j.succAbove =
      Matrix.of (fun i s ↦ κ (l i.succ) (r (j.succAbove s))) from rfl]
    ring

private theorem sorted_ofFn (S : Finset ℕ) {n : ℕ} (h : S.card = n) :
    S.sort (· ≤ ·) = List.ofFn (S.orderEmbOfFin h) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hi'
    simp [Finset.orderEmbOfFin_apply]

/-- For two equal-cardinality occupation states, the scalar from the full
contractions is the manuscript's signed integral Pascal minor. -/
theorem fullContractions_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card) :
    fullContractions kernelNumerator (I.sort (· ≤ ·)) (J.sort (· ≤ ·)) = pairing I J := by
  rw [sorted_ofFn I rfl, sorted_ofFn J h, fullContractions_eq_det]
  let A : Matrix (Fin I.card) (Fin I.card) ℤ :=
    Matrix.of (fun i j ↦ ((I.orderEmbOfFin rfl i + J.orderEmbOfFin h j).choose
      (I.orderEmbOfFin rfl i) : ℤ))
  let v (i : Fin I.card) : ℤ := (-1) ^ I.orderEmbOfFin rfl i
  change _ * (Matrix.of (fun i j ↦ v i * A i j)).det = _
  rw [Matrix.det_mul_column, pairing, stateMinor, dite_eq_left h, pairingSign, pow_add]
  have hs : (∑ i : Fin I.card, I.orderEmbOfFin rfl i) = ∑ i ∈ I, i := by
    conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl]
    rw [Finset.sum_map]; rfl
  change _ * ((∏ i, (-1 : ℤ) ^ I.orderEmbOfFin rfl i) * A.det) = _ * A.det
  rw [Finset.prod_pow_eq_pow_sum, hs, mul_assoc]

end Fermion

end

section -- Fermion/WickPairing

/-! # Full contractions of the two tagged field blocks -/

namespace Fermion

/-- Independently relabeling the two words pulls the scalar kernel back
along the two relabelings. -/
theorem fullContractions_map {α β R : Type*} [CommRing R] (κ : β → β → R)
    (f g : α → β) (l r : List α) :
    fullContractions κ (l.map f) (r.map g) =
      fullContractions (fun x y ↦ κ (f x) (g y)) l r := by
  induction l generalizing r with
  | nil =>
    change (∑ _ : Unit, if (r.map g).isEmpty then (1 : R) else 0) =
      ∑ _ : Unit, if r.isEmpty then (1 : R) else 0
    simp
  | cons x l ih =>
    simp only [List.map_cons, fullContractions_cons]
    apply Fintype.sum_equiv (finCongr (List.length_map (f := g)))
    intro j
    simp only [List.length_map, List.getElem_map, List.eraseIdx_map, ih]
    rfl

/-- The field's Boolean tag selects its formal variable. The numerator of
a contracted pair depends only on the two derivative orders. -/
theorem fullContractions_tagged_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card)
    (first second : Bool) :
    fullContractions (fun f g : Bool × ℕ ↦ kernelNumerator f.2 g.2)
      ((I.sort (· ≤ ·)).map (fun i ↦ (first, i)))
      ((J.sort (· ≤ ·)).map (fun j ↦ (second, j))) = pairing I J := by
  rw [fullContractions_map]
  exact fullContractions_kernelNumerator I J h

end Fermion

end

section -- Fermion/WickSum

/-! # Summation of the cleared matching coefficients -/

namespace Fermion

open Filter LaurentPolynomial
open scoped BigOperators

/-- The energy of the tagged, sorted list agrees with the state's energy. -/
theorem wordWeight_fieldWord (i : State) (b : Bool) :
    wordWeight Prod.snd (fieldWord b i) = weight i := by
  simp only [wordWeight, fieldWord, List.map_map]
  change (Multiset.map (fun t : ℕ ↦ 2*t+1) (i.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl

/-- Sum the stabilized matching coefficients. There are finitely many matchings,
and the completely contracted ones sum to the Pascal determinant. -/
theorem eventually_cleared_wick_sum (i j α β : State) (hij : i.card = j.card)
    (s : ℤ) (L : ℕ)
    (hterm : ∀ p : Matching (fieldWord false i) (fieldWord true j),
      ∀ᶠ N : ℕ in atTop,
        ((1 - T 1)^L * (p.weight (contractionPolynomial N) * mixedNormal p.residual α β)).coeff s -
        ((1 - T 1)^L * (p.weight (fun f g ↦ -(contractionPolynomial N g f)) *
          mixedNormal p.residual α β)).coeff s =
        (if p.residual.isEmpty then p.weight (fun f g ↦ kernelNumerator f.2 g.2) else 0) *
          (if α = β then 1 else 0)) :
    ∀ᶠ N : ℕ in atTop,
      ((1 - T 1)^L * (∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun f g ↦ -(contractionPolynomial N g f))) *
          mixedNormal p.residual α β)).coeff s = pairing i j * (if α = β then 1 else 0) := by
  filter_upwards [eventually_all.mpr hterm] with N hN
  rw [← fullContractions_tagged_kernelNumerator i j hij.symm false true]
  simp only [fullContractions, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sub, Finsupp.finsetSum_apply, Finsupp.sub_apply]
  exact Finset.sum_congr rfl (fun p _ ↦ hN p)

end Fermion

end

section -- Fermion/FermionLaurent

/-! # The equal-energy Laurent coefficient of the finite fermionic supercommutator -/

namespace Fermion

open Filter LaurentPolynomial

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity : Prop :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s : ℤ,
    ∀ᶠ N : ℕ in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
        pairing i j * (if a = b then 1 else 0)

end Fermion

end

section -- Fermion/WickIdentity

/-! # The integral shifted coefficient identity

At a fixed Laurent coefficient, all non-full matchings have their poles
cleared. The surviving full matchings contribute the signed Pascal determinant
times the identity in the input and output states.
-/

namespace Fermion

open Filter LaurentPolynomial

theorem laurentCrossingIdentity : LaurentCrossingIdentity := by
  intro i j a b hi hij _ s
  have hl {x : State} (c : Bool) : (fieldWord c x).length = x.card := by simp [fieldWord]
  have htag (x : State) (c : Bool) : ∀ f ∈ fieldWord c x, f.1 = c := by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    rfl
  have hne : fieldWord false i ≠ [] := by
    intro h
    have h' := hl (x := i) false
    rw [h, List.length_nil] at h'
    exact hi.card_pos.ne h'
  have het := eventually_cleared_wick_sum i j a b hij s (order (weight i) (weight j)) fun p ↦ by
    have h := p.eventually_clear_term (by simpa only [hl] using hij) hne (htag i false)
      (htag j true) a b s
    by_cases hp : p.residual = [] <;> simpa [hp, wordWeight_fieldWord] using h
  filter_upwards [het] with N hN
  intro α β ha hb
  rw [fieldMatrix_commutator_apply N i j α β]
  simpa only [ha, hb] using hN

end Fermion

end

section -- Fermion/FermionProduct

/-! # Extracting a pair of homogeneous field modes at a fixed energy -/

noncomputable section
namespace Fermion

open LaurentPolynomial

/-- If one Laurent variable is specialized to one, the missing exponent can
still be recovered from the total coupled degree of the two homogeneous modes. -/
private lemma coeff_pair (f g : ℤ → ℤ) (d e B w : ℤ)
    (hf : ∀ b, f b ≠ 0 → d = b) (hg : ∀ b, g b ≠ 0 → e = b)
    (hs : f d ≠ 0 → g e ≠ 0 → d + e = B) :
    (C (f d) * (C (g e) * T e) : LaurentPolynomial ℤ).coeff w =
      f (B-w) * g w := by
  rw [← mul_assoc, ← map_mul, ← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases he : e = w
  · subst w
    rw [ite_eq_left rfl]
    by_cases hg0 : g e = 0
    · simp [hg0]
    by_cases hd : d = B-e
    · rw [hd]
    have hfd : f d = 0 := by
      by_contra hn
      have := hs hn hg0
      omega
    have hfb : f (B-e) = 0 := by
      by_contra hn
      exact hd (hf _ hn)
    simp [hfd, hfb]
  · rw [ite_eq_right he]
    have hgw : g w = 0 := by
      by_contra hn
      exact he (hg _ hn)
    simp [hgw]

/-- One block uses the constant field, the other uses the Laurent variable.
In either multiplication order, equal total energy shift fixes the other
exponent once the Laurent degree is prescribed. -/
theorem coeff_field_pair {N : ℕ} (i j : State) (α β γ δ : FockState N) (L : ℕ) (w : ℤ)
    (hw : (weight α.val : ℤ) - weight β.val + (weight γ.val - weight δ.val) = 0)
    (hL : 2*(L : ℤ)+2 = (weight i : ℤ)+weight j) :
    (fieldMatrix N false i α β * fieldMatrix N true j γ δ).coeff w =
      blockMode i (-1-L-w) α.val β.val * blockMode j w γ.val δ.val := by
  rw [fieldMatrix_apply, fieldMatrix_apply]
  simp only [fieldExponent, Bool.false_eq_true, ↓reduceIte, T_zero, mul_one]
  let di := modeDegree (i.sort (· ≤ ·)) α.val β.val
  let dj := modeDegree (j.sort (· ≤ ·)) γ.val δ.val
  apply coeff_pair (fun b ↦ blockMode i b α.val β.val) (fun b ↦ blockMode j b γ.val δ.val)
    di dj (-1-L) w
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · intro h₁ h₂
    have h₃ := weight_eq_of_blockMode_ne_zero h₁
    have h₄ := weight_eq_of_blockMode_ne_zero h₂
    omega

end Fermion

end

end

section -- Fermion/FermionExtract

/-! # Extracting the two shifted integer matrix products -/

noncomputable section
namespace Fermion

open Finset Filter LaurentPolynomial

private theorem coeff_sign_mul (n : ℕ) (p : LaurentPolynomial ℤ) (w : ℤ) :
    (((-1 : LaurentPolynomial ℤ)^n) * p).coeff w = ((-1 : ℤ)^n) * p.coeff w := by
  rw [show (-1 : LaurentPolynomial ℤ)^n = C ((-1 : ℤ)^n) by simp,
    ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

private theorem coeff_supercomm {N : ℕ} (i j : State) (hi : i.Nonempty)
    (hij : i.card = j.card) (α β : FockState N) (hαβ : weight α.val = weight β.val)
    (s : ℤ) :
    (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
      truncatedRhs i j α.val β.val s N := by
  rw [coeff_clear_pow_multiplier]
  apply sum_congr rfl
  intro a _
  congr 1
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sign_mul, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  let L := order (weight i) (weight j)
  have hL := two_mul_order_add hi hij
  have hb : -1-(L : ℤ)-(s-a) = -s-1-L+a := by ring
  congr 1
  · trans ∑ k : FockState N, blockMode i (-s-1-L+a) α.val k.val *
      blockMode j (s-a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [coeff_field_pair i j α k k β L (s-a) (by omega) hL, hb]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode i (-s-1-L+a) α.val k * blockMode j (s-a) k β.val)
  · congr 1
    trans ∑ k : FockState N, blockMode j (s-a) α.val k.val *
      blockMode i (-s-1-L+a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [mul_comm (fieldMatrix N true j α k),
        coeff_field_pair i j k β α k L (s-a) (by omega) hL, hb, mul_comm]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode j (s-a) α.val k * blockMode i (-s-1-L+a) k β.val)

private theorem eventually_fits (a : State) : ∀ᶠ N : ℕ in atTop, a ∈ (range N).powerset := by
  filter_upwards [eventually_ge_atTop (weight a)] with N hN
  exact mem_powerset.mpr fun i hi ↦ mem_range.mpr ((mode_lt_weight hi).trans_le hN)

/-- The Laurent coefficient identity at equal weights implies the literal
two-mode coefficient identity at all weights. Different weights give zero
by homogeneity in each multiplication order. -/
theorem truncatedIdentity_of_laurent (h : LaurentCrossingIdentity) : TruncatedIdentity := by
  intro i j a b hi hij s
  change ∀ᶠ N : ℕ in atTop, pairing i j * (if a = b then 1 else 0) = truncatedRhs i j a b s N
  by_cases hab : weight a = weight b
  · filter_upwards [h i j a b hi hij hab s, eventually_fits a, eventually_fits b] with N hN ha hb
    let α : FockState N := ⟨a,ha⟩
    let β : FockState N := ⟨b,hb⟩
    exact (hN α β rfl rfl).symm.trans (coeff_supercomm i j hi hij α β hab s)
  · exact Eventually.of_forall fun N ↦ by
      rw [truncatedRhs_eq_zero_of_weight_ne hi hij hab]
      simp [show a ≠ b from fun he ↦ hab (congrArg weight he)]

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
