module
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Bounds
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Twin

namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

variable {R : Type*} [Ring R] {m : ℕ}

@[expose] public def twistDefect (n : ℕ) (L M : ℤ → R) (t : ℤ) :
    Matrix (Fin n) (Fin n) R :=
  diagonal (fun i : Fin n => M (i+t)) * icast R (shiftM n t) *
    diagonal (fun i : Fin n => L i) - icast R (shiftM n t)

namespace Compression

/-- Low columns. -/
def low (m : ℕ) : Matrix (Fin (2*m)) (Fin m) ℤ :=
  interpM m (fun i => i - (m : ℤ))

lemma low_snd (i j : Fin m) : low m (sndRow i) j = if i = j then 1 else 0 := by
  rw [low, interpM_apply, val_sndRow, Nat.cast_add, add_sub_cancel_left, cardPoly_nat]

/-- This weight vanishes on the second half. -/
def g (m : ℕ) (x : ℤ) := Ring.choose (x - (m : ℤ)) m

lemma g_snd (i : Fin m) : g m (sndRow i) = 0 := by
  rw [g, val_sndRow, Nat.cast_add, add_sub_cancel_left, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt i.isLt, Nat.cast_zero]

lemma g_dvd (i : Fin m) : g m i ∣ denom (2*m) :=
  choose_dvd_denom (.inl (by omega)) (by omega)

/-- High columns. -/
def high (m : ℕ) : Matrix (Fin (2*m)) (Fin m) ℤ :=
  of fun i j => if i = fstRow j then g m j else 0

lemma high_fst (i j : Fin m) :
    high m (fstRow i) j = if i = j then g m j else 0 := by
  simp [high, fstRow]

lemma high_snd (i j : Fin m) : high m (sndRow i) j = 0 := by
  simp [high, sndRow, fstRow]

lemma span (m : ℕ) :
    ∃ S T : Matrix (Fin m) (Fin (2*m)) ℤ,
      low m * S + high m * T = denom (2*m) • 1 := by
  let S : Matrix (Fin m) (Fin (2*m)) ℤ :=
    of (fun i j => (1 : Matrix (Fin (2*m)) _ ℤ) (sndRow i) j)
  let A := 1 - low m * S
  have ha (i j) : A (sndRow i) j = 0 := by
    simp [A, Matrix.mul_apply, low_snd, S]
  choose q hq using fun i : Fin m => g_dvd i
  let T := of fun i j => q i * A (fstRow i) j
  have ht : high m * T = denom (2*m) • A := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    induction i using twinCases with
    | h₁ i => simp [high_fst, T, ← mul_assoc, ← hq]
    | h₂ i => simp [high_snd, ha]
  refine ⟨denom (2*m) • S, T, ?_⟩
  rw [ht, Matrix.mul_smul, ← smul_add]
  simp [A]

variable {L M : ℤ → R}

lemma defect_low (hL : IsMahler (m+1) L) (hinv : ∀ x, M x * L x = 1) (t : ℤ) :
    twistDefect (2*m) L M t * icast R (low m) = 0 := by
  rw [twistDefect, Matrix.sub_mul, sub_eq_zero, Matrix.mul_assoc, Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp only [diagonal_mul, icast_apply, shiftM_apply]
  let f (x : ℤ) : R := cardPoly j (x - (m : ℤ))
  have hf : IsMahler m f := ((isMahler_cardPoly j).shift (-(m:ℤ))).cast R
  have hLf : IsMahler (2*m) (fun x => L x * f x) := (hL.mul hf).mono (by omega)
  change M (i+t) * (∑ k : Fin (2*m), (cardPoly k (i+t) : R) * (L k * f k))
    = ∑ k : Fin (2*m), (cardPoly k (i+t) : R) * f k
  rw [hLf.interp_mul, (hf.mono (show m ≤ 2*m by omega)).interp_mul,
    ← mul_assoc, hinv, one_mul]

lemma card_weight (j : Fin m) (y : ℤ) :
    cardPoly (fstRow j) y * g m j = g m y * cardPoly j y := by
  have hg : IsMahler (m+1) (g m) := (isMahler_choose m).shift (-(m:ℤ))
  have h : IsMahler (2*m) (fun x => g m x * cardPoly j x) :=
    (hg.mul (isMahler_cardPoly j)).mono (by omega)
  rw [← h.interp_int y, sum_twin]
  simp [val_fstRow, cardPoly_nat, g_snd]

def defectCol (L M : ℤ → R) (j : Fin m) (x : ℤ) : R :=
  (cardPoly j x : R) * (M x * L j - 1)

lemma defect_apply (t : ℤ) (i j : Fin m) :
    twistDefect m L M t i j = defectCol L M j (i+t) := by
  rw [twistDefect, Matrix.sub_apply, mul_diagonal, diagonal_mul, icast_apply, shiftM_apply,
    defectCol, mul_sub, mul_one, ← (Int.cast_commute _ (M (i+t))).eq, mul_assoc]

lemma defectCol_interp (hM : IsMahler (m+1) M) (hinv : ∀ x, M x * L x = 1)
    (j : Fin m) (y : ℤ) :
    defectCol L M j y =
      ∑ k : Fin m, (cardPoly (sndRow k) y : R) * twistDefect m L M m k j := by
  have h : IsMahler (m+1) (fun x => M x * L j - 1) :=
    (hM.post (· * L j) (fun _ _ => add_mul ..)).sub ((IsMahler.const 1).mono (by omega))
  have hc : IsMahler (2*m) (defectCol L M j) :=
    (((isMahler_cardPoly j).cast R).mul h).mono (by omega)
  have hz (k : Fin m) : defectCol L M j (fstRow k) = 0 := by
    rw [defectCol, val_fstRow, cardPoly_nat]
    split
    · subst k; rw [hinv, sub_self, mul_zero]
    · simp
  rw [← hc.interp_mul y, sum_twin]
  simp [hz, defect_apply, val_sndRow, add_comm]

lemma defectCol_high (j : Fin m) (y : ℤ) :
    defectCol L M (fstRow j) y * (g m j : R) =
      (g m y : R) * defectCol L M j y := by
  rw [← (Int.cast_commute (g m j) _).eq, defectCol, defectCol, val_fstRow,
    ← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul,
    mul_comm (g m (j : ℤ)), card_weight]

def scatter (m : ℕ) (t : ℤ) : Matrix (Fin (2*m)) (Fin m) ℤ :=
  of fun i k => g m (i+t) * cardPoly (sndRow k) (i+t)

lemma defect_high (hM : IsMahler (m+1) M) (hinv : ∀ x, M x * L x = 1) (t : ℤ) :
    twistDefect (2*m) L M t * icast R (high m) =
      icast R (scatter m t) * twistDefect m L M m := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [icast_apply, high, of_apply, apply_ite ((↑) : ℤ → R), Int.cast_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [defect_apply, defectCol_high, defectCol_interp hM hinv]
  simp [Finset.mul_sum, scatter, mul_assoc]

end Compression

open Compression

universe u

/-- Universal compression. `A` may depend on the shift; `B` need not. -/
public theorem twistDefect_compression (m : ℕ) :
    ∃ B : Matrix (Fin m) (Fin (2*m)) ℤ,
    ∀ t : ℤ, ∃ A : Matrix (Fin (2*m)) (Fin m) ℤ,
    ∀ {R : Type u} [Ring R] {L M : ℤ → R},
      IsMahler (m+1) L → IsMahler (m+1) M → (∀ x, M x * L x = 1) →
        denom (2*m) • twistDefect (2*m) L M t =
          icast R A * twistDefect m L M m * icast R B := by
  obtain ⟨S, B, h⟩ := span m
  refine ⟨B, fun t => ⟨scatter m t, ?_⟩⟩
  intro R _ L M hL hM hinv
  have cast_add (P Q : Matrix (Fin (2*m)) (Fin (2*m)) ℤ) :
      icast R (P + Q) = icast R P + icast R Q := by
    ext; simp [icast_apply]
  rw [← Matrix.mul_one (twistDefect (2*m) L M t), ← Matrix.mul_smul,
    ← icast_one R, ← icast_zsmul, ← h, cast_add, icast_mul, icast_mul,
    Matrix.mul_add, ← Matrix.mul_assoc, defect_low hL hinv, Matrix.zero_mul, zero_add,
    ← Matrix.mul_assoc, defect_high hM hinv]

end OAI.NumberTheory.RankCircuits.Pas
