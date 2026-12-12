module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.Groups.RSys.BlockMap
public import OAI.NumberTheory.Transcendence.Torsion.QZ

/-!
# Wire matrices on blocks

A convenience API for *p-adic Schanuel* §12.

* `OAI.NumberTheory.Transcendence.mv` acts on the scalar wire module (over a product of residue rings).
  Here are action formulas on blocks.
* Markings are general linear group elements over that product.
  `Respects` means a fixed integral matrix intertwines.
  We use RSys' API of commuting matrix squares and block constructors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.LocalEstimates.BlockMatrices
open Matrix Groups

/-! ## On the wire -/

section MV

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
variable {i j k l : Type*} {σ : Type*} {I J : σ → Type*}

theorem mv_fromRows [Fintype i] (A : Matrix j i R) (B : Matrix k i R) (x : i → W) :
    mv (fromRows A B) x = Sum.elim (mv A x) (mv B x) := by
  funext t
  cases t <;> rfl

theorem mv_fromCols [Fintype i] [Fintype j]
    (A : Matrix k i R) (B : Matrix k j R) (x : i ⊕ j → W) :
    mv (fromCols A B) x = mv A (x ∘ Sum.inl) + mv B (x ∘ Sum.inr) := by
  funext a
  rw [mv_apply, Fintype.sum_sum_type]
  rfl

theorem mv_fromBlocks_diag [Fintype i] [Fintype j]
    (A : Matrix k i R) (B : Matrix l j R) (x : i ⊕ j → W) :
    mv (fromBlocks A 0 0 B) x =
      Sum.elim (mv A (x ∘ Sum.inl)) (mv B (x ∘ Sum.inr)) := by
  funext t
  cases t <;> simp [mv_apply, Fintype.sum_sum_type]

theorem mv_blockRows [Fintype i] (A : ∀ s, Matrix (I s) i R) (x : i → W) :
    mv (blockRows A) x = fun p => mv (A p.1) x p.2 := rfl

theorem mv_blockCols [Fintype σ] [∀ s, Fintype (I s)]
    (A : ∀ s, Matrix i (I s) R) (x : Sigma I → W) :
    mv (blockCols A) x = ∑ s, mv (A s) (x ∘ Sigma.mk s) := by
  funext t
  rw [mv_apply, Fintype.sum_sigma, Finset.sum_apply]
  rfl

variable [Fintype σ] [∀ s, Fintype (I s)]

theorem mv_blockOut (s : σ) (x : Sigma I → W) :
    mv (blockOut I R s) x = x ∘ Sigma.mk s := by
  classical
  have e : blockOut I R s = (1 : Matrix (Sigma I) (Sigma I) R).submatrix (Sigma.mk s) id := by
    simpa using blockOut_mul (1 : Matrix (Sigma I) (Sigma I) R) s
  rw [e]
  funext t
  exact congrFun (one_mv (R := R) x) ⟨s, t⟩

theorem mv_blockIn_same (s : σ) (x : I s → W) :
    mv (blockIn I R s) x ∘ Sigma.mk s = x := by
  classical
  rw [← mv_blockOut (R := R), ← mul_mv, blockOut_blockIn, one_mv]

theorem mv_blockIn_ne {s t : σ} (h : t ≠ s) (x : I s → W) :
    mv (blockIn I R s) x ∘ Sigma.mk t = 0 := by
  rw [← mv_blockOut (R := R), ← mul_mv, blockOut_blockIn_ne _ _ h, zero_mv]

theorem mv_blockDiagonal' [DecidableEq σ] [∀ s, Fintype (J s)]
    (A : ∀ s, Matrix (J s) (I s) R) (x : Sigma I → W) :
    mv (blockDiagonal' A) x =
      fun p => mv (A p.1) (x ∘ Sigma.mk p.1) p.2 := by
  funext p
  obtain ⟨s, t⟩ := p
  change (mv _ x ∘ Sigma.mk s) t = mv (A s) (x ∘ Sigma.mk s) t
  rw [← mv_blockOut (R := R), ← mul_mv, blockOut_blockDiagonal', mul_mv, mv_blockOut]

theorem mv_blockDiagonal'_comp [DecidableEq σ] [∀ s, Fintype (J s)]
    (A : ∀ s, Matrix (J s) (I s) R) (x : Sigma I → W) (s : σ) :
    mv (blockDiagonal' A) x ∘ Sigma.mk s = mv (A s) (x ∘ Sigma.mk s) := by
  rw [mv_blockDiagonal']
  rfl

variable [Fintype i] [DecidableEq i]

theorem mv_gl_inv_cancel (g : GL i R) (x : i → W) :
    mv (g⁻¹).val (mv g.val x) = x := by
  rw [← mul_mv, Units.inv_mul, one_mv]

theorem mv_gl_cancel_inv (g : GL i R) (x : i → W) :
    mv g.val (mv (g⁻¹).val x) = x := mv_gl_inv_cancel g⁻¹ x

theorem mv_gl_bijective (g : GL i R) : Function.Bijective (mv g.val (M := W)) :=
  ⟨(Function.LeftInverse.injective (mv_gl_inv_cancel g)),
    (Function.RightInverse.surjective (mv_gl_cancel_inv g))⟩

end MV

/-! ## Intertwining -/

section

variable {R : Type*} [CommRing R] {i j k l : Type*}
  [Fintype i] [Fintype j] [Fintype k] [Fintype l]
  [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]

/-- Compatibility of a fixed integer matrix with markings. -/
def Respects (f : Matrix j i ℤ) (a : GL i R) (b : GL j R) : Prop :=
  f.map (Int.castRingHom R) * a.val = b.val * f.map (Int.castRingHom R)

namespace Respects

theorem one (a : GL i R) : Respects 1 a a := by
  simp [Respects]

theorem zero (a : GL i R) (b : GL j R) : Respects 0 a b := by
  simp [Respects]

variable {f : Matrix j i ℤ} {a : GL i R} {b : GL j R}

theorem comp {g : Matrix k j ℤ} {c : GL k R}
    (hg : Respects g b c) (hf : Respects f a b) :
    Respects (g * f) a c := by
  unfold Respects
  rw [Matrix.map_mul]
  exact msq_comp hg hf

theorem mv_comm {W : Type*} [AddCommGroup W] [Module R W]
    (hf : Respects f a b) (x : i → W) :
    mv f (mv a.val x) = mv b.val (mv f x) := by
  rw [← mv_intCast (R := R), ← mv_intCast (R := R) f x,
      ← mul_mv, ← mul_mv]
  exact congrArg (mv · x) hf

theorem of_mv (h : ∀ x : i → R, mv f (mv a.val x) = mv b.val (mv f x)) :
    Respects f a b := by
  apply Matrix.ext_of_mulVec_single
  intro s
  simpa only [← mv_eq_mulVec, mul_mv, mv_intCast] using h (Pi.single s 1)

theorem inv (hf : Respects f a b) : Respects f a⁻¹ b⁻¹ := msq_inv hf

theorem mul {a' : GL i R} {b' : GL j R}
    (h : Respects f a b) (h' : Respects f a' b') :
    Respects f (a * a') (b * b') := msq_mul h h'

theorem neg (hf : Respects f a b) : Respects (-f) a b := by
  unfold Respects at *
  rw [Matrix.map_neg, Matrix.neg_mul, Matrix.mul_neg, hf]
  simp

theorem add {g : Matrix j i ℤ}
    (hf : Respects f a b) (hg : Respects g a b) :
    Respects (f + g) a b := by
  unfold Respects at *
  rw [Matrix.map_add, Matrix.add_mul, Matrix.mul_add, hf, hg]
  simp

theorem fromRows {g : Matrix k i ℤ} {c : GL k R}
    (hf : Respects f a b) (hg : Respects g a c) :
    Respects (Matrix.fromRows f g) a (glSum (b, c)) := by
  unfold Respects
  rw [fromRows_map]
  exact msq_fromRows hf hg

theorem fromCols {g : Matrix j k ℤ} {c : GL k R}
    (hf : Respects f a b) (hg : Respects g c b) :
    Respects (Matrix.fromCols f g) (glSum (a, c)) b := by
  unfold Respects
  rw [fromCols_map]
  exact msq_fromCols hf hg

theorem sum {g : Matrix l k ℤ} {c : GL k R} {d : GL l R}
    (hf : Respects f a b) (hg : Respects g c d) :
    Respects (fromBlocks f 0 0 g) (glSum (a, c)) (glSum (b, d)) := by
  unfold Respects
  rw [fromBlocks_map, Matrix.map_zero, Matrix.map_zero]
  · exact msq_sum hf hg
  · simp
  · simp

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {I J : σ → Type*}
  [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]

theorem blockOut (m : ∀ s, GL (I s) R) (s : σ) :
    Respects (Groups.blockOut I ℤ s) (glBlock m) (m s) := by
  apply of_mv
  intro x
  rw [mv_blockOut, mv_blockOut, glBlock_val, mv_blockDiagonal'_comp]

theorem blockRows {m : ∀ s, GL (I s) R} {g : ∀ s, Matrix (I s) i ℤ}
    (hg : ∀ s, Respects (g s) a (m s)) :
    Respects (Groups.blockRows g) a (glBlock m) := by
  apply of_mv
  intro x
  rw [glBlock_val, mv_blockDiagonal', mv_blockRows, mv_blockRows]
  funext p
  exact congrFun ((hg p.1).mv_comm x) p.2

theorem blockCols {m : ∀ s, GL (I s) R} {g : ∀ s, Matrix i (I s) ℤ}
    (hg : ∀ s, Respects (g s) (m s) a) :
    Respects (Groups.blockCols g) (glBlock m) a := by
  apply of_mv
  intro x
  rw [glBlock_val, mv_blockCols, mv_blockCols, ← mvAdd_apply a.val, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mv_blockDiagonal'_comp, (hg s).mv_comm, mvAdd_apply]

theorem blockIn (m : ∀ s, GL (I s) R) (s : σ) :
    Respects (Groups.blockIn I ℤ s) (m s) (glBlock m) := by
  apply of_mv
  intro x
  rw [glBlock_val]
  suffices ∀ t, mv (Groups.blockIn I ℤ s) (mv (m s).val x) ∘ Sigma.mk t =
      mv (Matrix.blockDiagonal' fun t => (m t).val)
        (mv (Groups.blockIn I ℤ s) x) ∘ Sigma.mk t by
    funext p
    exact congrFun (this p.1) p.2
  intro t
  rw [mv_blockDiagonal'_comp]
  by_cases e : t = s
  · subst t
    rw [mv_blockIn_same, mv_blockIn_same]
  rw [mv_blockIn_ne e, mv_blockIn_ne e, mv_zero]

theorem blockDiagonal' {m : ∀ s, GL (I s) R} {n : ∀ s, GL (J s) R}
    {g : ∀ s, Matrix (J s) (I s) ℤ}
    (hg : ∀ s, Respects (g s) (m s) (n s)) :
    Respects (Matrix.blockDiagonal' g) (glBlock m) (glBlock n) := by
  apply of_mv
  intro x
  simp only [glBlock_val, mv_blockDiagonal']
  funext p
  exact congrFun ((hg p.1).mv_comm (x ∘ Sigma.mk p.1)) p.2

end Respects
end

end OAI.NumberTheory.Transcendence.LocalEstimates.BlockMatrices
