module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rank

/-!
# Quantitative rank algebra

Proves the `RankAPI` estimates via the MS stack-rank identities (670–679, 750–757). `RankTest` lets us do the algebra already at
the level of the final rank test.
We work over the coefficient ring before regular expansion; the rank axioms
lift to this ring by functoriality of expansion. The average-rank argument
uses the `Moment` certificate from `WronskiAPI` over the same ring.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open Matrix

variable {S T : Type} [CommRing S] [CommRing T]
variable {m n k l : Type}
  [Fintype m] [Fintype n] [Fintype k] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [DecidableEq l]

namespace RankTest

variable (R : RankTest S)

/-! ## Rank calculus -/

lemma sandwich (L : Matrix k m S) (A : Matrix m n S) (H : Matrix n l S) :
    R.rk (L * A * H) ≤ R.rk A :=
  (R.mono _ _).1.trans (R.mono _ _).2

lemma row_bound (A : Matrix m n S) :
    R.rk A ≤ Fintype.card m := by
  simpa only [Matrix.one_mul, R.one] using (R.mono (1 : Matrix m m S) A).1

lemma sub_le (A : Matrix m n S) (e : k → m) (f : l → n) :
    R.rk (A.submatrix e f) ≤ R.rk A := by
  have h := R.sandwich (submatrix 1 e (Equiv.refl m)) A (submatrix 1 (Equiv.refl n) f)
  rw [one_submatrix_mul, mul_submatrix_one, submatrix_submatrix] at h
  exact h

lemma relabel (A : Matrix m n S) (e : k ≃ m) (f : l ≃ n) :
    R.rk (A.submatrix e f) = R.rk A := by
  refine (R.sub_le _ _ _).antisymm ?_
  simpa using R.sub_le (A.submatrix e f) e.symm f.symm

lemma nonneg (A : Matrix m n S) : 0 ≤ R.rk A := by
  let e : Empty → m := Empty.elim
  let f : Empty → n := Empty.elim
  have E : A.submatrix e f = 1 := Subsingleton.elim ..
  simpa only [E, R.one, Fintype.card_empty, Nat.cast_zero] using R.sub_le A e f

def peel (m : Type) (j : ℕ) : m ⊕ m × Fin j ≃ m × Fin (j + 1) where
  toFun := Sum.elim (fun a => (a, 0)) (fun p => (p.1, p.2.succ))
  invFun p := Fin.cases (.inl p.1) (fun i => .inr (p.1, i)) p.2
  left_inv := by rintro (a | p) <;> simp
  right_inv := by rintro ⟨a, i⟩; cases i using Fin.cases <;> simp

lemma sum_rk {j : ℕ} (A : Fin j → Matrix m m S) :
    R.rk (blockDiagonal A) = ∑ i, R.rk (A i) := by
  induction j with
  | zero =>
    rw [show blockDiagonal A = 1 from Subsingleton.elim .., R.one]
    simp
  | succ j ih =>
    have h : (blockDiagonal A).submatrix (peel m j) (peel m j) =
        fromBlocks (A 0) 0 0 (blockDiagonal fun i => A i.succ) := by
      ext (a | a) (b | b) <;> simp [peel, blockDiagonal_apply, Ne.symm (Fin.succ_ne_zero _)]
    rw [← R.relabel _ (peel m j) (peel m j), h, R.blocks, ih, Fin.sum_univ_succ]

lemma scalar (s : S) :
    R.rk (s • (1 : Matrix m m S)) =
      (Fintype.card m : ℝ) * R.rk (s • (1 : Matrix Unit Unit S)) := by
  let e : Unit × Fin (Fintype.card m) ≃ m :=
    (Equiv.punitProd _).trans (Fintype.equivFin m).symm
  rw [← R.relabel _ e e, submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv,
    ← blockDiagonal_one, ← blockDiagonal_smul, R.sum_rk]
  simp

/-- A compression to a scalar with loss at most `δ` gives a rank lower bound. -/
lemma lower {A : Matrix m n S} {L : Matrix k m S} {H : Matrix n k S} {s : S} {δ : ℝ}
    (bound : 1 - δ ≤ R.rk (s • (1 : Matrix Unit Unit S)))
    (cert : L * A * H = s • 1) :
    (Fintype.card k : ℝ) * (1 - δ) ≤ R.rk A := by
  have h := R.sandwich L A H
  rw [cert, R.scalar] at h
  exact le_trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)) h

/-- Rank of the joint reading. Change input coordinates to `x - Pz, z`,
then subtract the contribution of `x - Pz` from the `A` output. -/
lemma stack_eye (A : Matrix m n S) (P : Matrix n k S) :
    R.rk (fromRows (fromCols A 0) (fromCols 1 (-P))) =
      (Fintype.card n : ℝ) + R.rk (A * P) := by
  let I := (1 : Matrix n n S)
  let M := fromBlocks A 0 I (-P)
  let D := fromBlocks I 0 0 (A * P)
  have eq : fromRows (fromCols A 0) (fromCols 1 (-P)) = M := by
    ext (i | i) (j | j) <;> rfl
  rw [eq, ← R.one, ← R.blocks]
  change R.rk M = R.rk D
  have em : M = fromBlocks A 1 I 0 * D * fromBlocks 1 (-P) 0 1 := by
    simp [I, M, D, fromBlocks_multiply]
  have ed : D = fromBlocks 0 I 1 (-A) * M * fromBlocks 1 P 0 1 := by
    simp [I, M, D, fromBlocks_multiply]
  apply le_antisymm
  · rw [em]; exact R.sandwich ..
  · rw [ed]; exact R.sandwich ..

end RankTest

lemma Full.cols {A : Matrix m n S} (h : Full A) (B : Matrix m k S) : Full (fromCols A B) := by
  rcases h with ⟨G, hG⟩
  exact ⟨fromRows G 0, by rw [fromCols_mul_fromRows, hG, Matrix.mul_zero, add_zero]⟩

lemma full_id : Full (1 : Matrix n n S) := ⟨1, Matrix.one_mul _⟩

/-! ## The estimates -/

variable {r b : ℕ}

/-- Two-sided rank-loss estimate by factoring and compression. -/
lemma rank (P : Matrix (Fin r) (Fin b) S) (a : ℕ) (s : S)
    (cert : Certificate P a s) : RankClaim P a s := by
  rcases cert with ⟨⟨A, B, factor⟩, L, H, c, hc⟩
  refine ⟨c, ?_⟩
  rintro X δ ⟨R, bound, dist⟩
  have lo := R.lower bound hc
  have hi : R.rk P ≤ Fintype.card (Fin a) := by
    rw [factor]
    exact (R.mono _ _).2.trans (R.row_bound B)
  rw [Fintype.card_fin] at lo hi
  rw [loss, dist _ _ (full_id.cols _) (full_id.cols _),
    R.stack_eye, Matrix.one_mul]
  constructor
  · linarith only [hi]
  · linarith only [lo]

lemma truncated (b d j : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (b : ℝ) * j - b * d - (b : ℝ) * j * δ ≤
      (b : ℝ) * ((j - d : ℕ) : ℝ) * (1 - δ) := by
  have h₁ : ((j - d : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le _ _
  have h₂ : (j : ℝ) ≤ ((j - d : ℕ) : ℝ) + d := by exact_mod_cast (show j ≤ j - d + d by omega)
  have q := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b)
  have p := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg b)
  linarith only [q, mul_le_mul_of_nonneg_right p hδ]

/-- The complementary coordinates estimate. Here we use the Wronskian certificate
directly for a lower bound on the rank of the sum of the blocks (direct sum). -/
lemma average [WronskiAPI] (P : Matrix (Fin r) (Fin b) S) (s : S) (h : b ≤ r)
    {j : ℕ} (u : Fin j → S) (cert : Moment P s u) :
    AverageClaim P s u := by
  rcases cert with ⟨L, H, c, hc⟩
  refine ⟨c, ?_⟩
  rintro X δ ⟨R, bound, dist⟩
  have hδ : 0 ≤ δ := by
    have t := bound.trans (R.row_bound _)
    simpa using t
  have e (v : S) : shortfall X P v = 2 * (b : ℝ) - 2 * R.rk (wr b r v * P) := by
    rw [shortfall, dist _ _ ((WronskiAPI.full h v).cols _) (full_id.cols _),
      R.stack_eye, Fintype.card_fin, Fintype.card_fin]
    ring
  constructor
  · intro i
    rw [e]
    have hi := R.row_bound (wr b r (u i) * P)
    rw [Fintype.card_fin] at hi
    constructor
    · linarith only [hi]
    · linarith only [R.nonneg (wr b r (u i) * P)]
  · have lo := R.lower bound hc
    rw [R.sum_rk, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at lo
    have est := (truncated _ _ _ hδ).trans lo
    rw [Nat.cast_mul, Nat.cast_sub h] at est
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    linarith only [est]

/-! ## Extension via coefficient expansion -/

variable {e : Type} [Fintype e] [DecidableEq e] (f : T →+* Matrix e e S)

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k] in
lemma expand_mul (A : Matrix m n T) (B : Matrix n k T) :
    expand f (A * B) = expand f A * expand f B := by
  ext
  simp [expand, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

omit [Fintype m] in
lemma expand_one :
    expand f (1 : Matrix m m T) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j <;> simp [expand, Matrix.one_apply, h]

lemma expand_full (A : Matrix m n T) (h : Full A) : Full (expand f A) := by
  rcases h with ⟨B, eq⟩
  exact ⟨expand f B, by rw [← expand_mul, eq, expand_one]⟩

lemma blocks_expand (R : RankTest S) (A : Matrix m k T) (B : Matrix n l T) :
    R.rk (expand f (fromBlocks A 0 0 B)) = R.rk (expand f A) + R.rk (expand f B) := by
  rw [← R.blocks, ← R.relabel (fromBlocks _ _ _ _)
    (Equiv.sumProdDistrib m n e) (Equiv.sumProdDistrib k l e)]
  congr 1
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [expand]

lemma rows_expand (R : RankTest S) (A : Matrix m k T) (B : Matrix n k T) :
    R.rk (expand f (fromRows A B)) = R.rk (fromRows (expand f A) (expand f B)) := by
  rw [← R.relabel (fromRows _ _) (Equiv.sumProdDistrib m n e) (Equiv.refl _)]
  congr 1
  ext ⟨i | i, a⟩ <;> rfl

variable [Nonempty e]

/-- Lift a rank on the base ring to one on the coefficient ring, dividing
by the number of basis elements. -/
def extendRank (R : RankTest S) : RankTest T where
  rk A := R.rk (expand f A) / Fintype.card e
  one := by
    intro m _ _
    have pos : (0 : ℝ) < Fintype.card e := Nat.cast_pos.mpr Fintype.card_pos
    rw [expand_one, R.one, Fintype.card_prod, Nat.cast_mul, mul_div_cancel_right₀ _ pos.ne']
  mono A B := by
    rw [expand_mul]
    have h := R.mono (expand f A) (expand f B)
    exact h.imp (div_le_div_of_nonneg_right · (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right · (Nat.cast_nonneg _))
  blocks A B := by rw [blocks_expand, add_div]

lemma coeffs (t : T) (s : S) (eq : f t = s • 1)
    (X : Ruler S) (δ : ℝ) (h : X.Valid s δ) :
    (X.coeffs f).Valid t δ := by
  rcases h with ⟨R, bound, dist⟩
  have pos : (0 : ℝ) < Fintype.card e := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨extendRank f R, ?_, ?_⟩
  · have he : expand f (t • (1 : Matrix Unit Unit T)) = s • 1 := by
      ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
      simp [expand, eq, Matrix.one_apply]
    simp only [extendRank]
    rw [he, R.scalar, Fintype.card_prod, Fintype.card_unit, one_mul,
      mul_div_cancel_left₀ _ pos.ne']
    exact bound
  · intro m _ _ n _ _ k _ _ A B hA hB
    simp only [extendRank, Ruler.coeffs]
    rw [rows_expand,
      dist _ _ (expand_full f A hA) (expand_full f B hB)]
    simp only [Fintype.card_prod, Nat.cast_mul]
    rw [sub_div, sub_div, mul_div_assoc,
      mul_div_cancel_right₀ _ pos.ne', mul_div_cancel_right₀ _ pos.ne']

/-- Close the rank algebra. Only `average` needs `WronskiAPI`. -/
public theorem proveRank [WronskiAPI] : RankAPI where
  main P a s cert := rank P a s cert
  average f P s h hp cert _ u hu :=
    average P s h _ (WronskiAPI.cert f P s h hp cert u hu)
  coeffs f := coeffs f
  expandFull f _ _ _ _ _ _ A h := expand_full f A h
  colsFull _ B h := h.cols B

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
