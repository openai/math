module
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Core
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-! Mahler interpolation matrices, with convention acting on column vectors. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

variable {ι κ : Type*} {m : ℕ}

/-- Binomial evaluation matrix. -/
def binM (m : ℕ) (z : ι → ℤ) : Matrix ι (Fin m) ℤ :=
  of fun i j => Ring.choose (z i) j

/-- Binomial evaluation at consecutive natural points. -/
def pasM (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  binM m (fun i => i)

/-- Inverse of `pasM`. -/
def diffM (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  of fun i j => (-1)^(i.val-j.val) * i.val.choose j

/-- Interpolation from consecutive natural points to nodes `z`. -/
def interpM (m : ℕ) (z : ι → ℤ) : Matrix ι (Fin m) ℤ :=
  binM m z * diffM m

/-- Action translating row locations: value at `i` becomes previous value at `i+t`. -/
def shiftM (m : ℕ) (t : ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  interpM m (fun i => i+t)

/-- Column fundamental polynomials. -/
def cardPoly (j : Fin m) (x : ℤ) : ℤ :=
  ∑ i : Fin m, Ring.choose x i * diffM m i j

/-- Cast integer matrix. -/
def icast (R : Type*) [Ring R] (P : Matrix ι κ ℤ) : Matrix ι κ R := P.map (↑)

section icast
variable (R : Type*) [Ring R] (P Q : Matrix ι κ ℤ) {α : Type*}

lemma icast_apply (i : ι) (j : κ) : icast R P i j = (P i j : R) := rfl

lemma icast_mul [Fintype κ] (B : Matrix κ α ℤ) :
    icast R (P * B) = icast R P * icast R B := Matrix.map_mul (f := Int.castRingHom R)

lemma icast_one [DecidableEq ι] : icast R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [icast_apply, Matrix.one_apply]

lemma icast_zsmul (d : ℤ) : icast R (d • P) = d • icast R P := by
  ext i j; simp [icast_apply, Matrix.smul_apply, zsmul_eq_mul]

lemma icast_int : icast ℤ P = P := by
  ext i j; simp [icast_apply]

end icast

lemma binM_apply (z : ι → ℤ) (i : ι) (j : Fin m) :
    binM m z i j = Ring.choose (z i) j := rfl

lemma pasM_apply (i j : Fin m) : pasM m i j = i.val.choose j :=
  Ring.choose_natCast ..

lemma diffM_apply (i j : Fin m) : diffM m i j = (-1)^(i.val-j.val) * i.val.choose j := rfl

lemma interpM_apply (z : ι → ℤ) (i : ι) (j : Fin m) :
    interpM m z i j = cardPoly j (z i) := rfl

lemma shiftM_apply (t : ℤ) (i j : Fin m) :
    shiftM m t i j = cardPoly j (i+t) := rfl

lemma isMahler_cardPoly (j : Fin m) : IsMahler m (cardPoly j) :=
  .sum _ (fun i _ => ((isMahler_choose i).post (· * diffM m i j)
    (fun _ _ => add_mul ..)).mono i.isLt)

section
variable {A : Type*} [AddCommGroup A]

lemma cardPoly_eval (f : ℤ → A) (x : ℤ) :
    ∑ j : Fin m, cardPoly j x • f j =
      ∑ j : Fin m, Ring.choose x j • mcoeff f j := by
  simp only [cardPoly, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mcoeff_eq_sum f i, Finset.smul_sum]
  rfl

lemma IsMahler.interp {f : ℤ → A} (hf : IsMahler m f) (x : ℤ) :
    ∑ j : Fin m, cardPoly j x • f j = f x := by
  rw [cardPoly_eval, ← hf.newton]

end

lemma cardPoly_nat (j i : Fin m) : cardPoly j i = if i = j then 1 else 0 := by
  let f (x : ℤ) := if x = j then (1 : ℤ) else 0
  have h := cardPoly_eval (m := m) f i
  rw [← newton_nat] at h
  simpa [f, Fin.val_inj] using h

lemma pasM_mul_diffM (m : ℕ) : pasM m * diffM m = 1 := by
  ext i j; exact cardPoly_nat j i

lemma diffM_mul_pasM (m : ℕ) : diffM m * pasM m = 1 :=
  _root_.mul_eq_one_comm.mp (pasM_mul_diffM m)

lemma interpM_mul_pasM (z : ι → ℤ) :
    interpM m z * pasM m = binM m z := by
  rw [interpM, Matrix.mul_assoc, diffM_mul_pasM, Matrix.mul_one]

section
variable {R : Type*} [Ring R] {f : ℤ → R}

lemma IsMahler.interp_mul (hf : IsMahler m f) (x : ℤ) :
    ∑ j : Fin m, (cardPoly j x : R) * f j = f x := by
  simpa only [zsmul_eq_mul] using hf.interp x

lemma IsMahler.interp_vec (hf : IsMahler m f) (z : ι → ℤ) :
    icast R (interpM m z) *ᵥ (fun j => f j) = fun i => f (z i) := by
  funext i
  exact hf.interp_mul _

lemma IsMahler.shift_vec (hf : IsMahler m f) (t : ℤ) :
    icast R (shiftM m t) *ᵥ (fun j => f j) = fun i : Fin m => f (i+t) :=
  hf.interp_vec (fun i : Fin m => i+t)

lemma IsMahler.interp_int {f : ℤ → ℤ} (hf : IsMahler m f) (x : ℤ) :
    ∑ j : Fin m, cardPoly j x * f j = f x := by
  simpa using hf.interp_mul x

end

lemma interpM_mul_shiftM (z : ι → ℤ) (t : ℤ) :
    interpM m z * shiftM m t = interpM m (fun i => z i + t) := by
  ext i j
  exact ((isMahler_cardPoly j).shift t).interp_int _

lemma shiftM_add (s t : ℤ) :
    shiftM m (s+t) = shiftM m s * shiftM m t := by
  simpa [shiftM, add_assoc] using (interpM_mul_shiftM (m := m) (fun i : Fin m => i+s) t).symm

lemma shiftM_zero (m : ℕ) : shiftM m 0 = 1 := by
  ext i j; rw [shiftM_apply, add_zero, cardPoly_nat, Matrix.one_apply]

open fwdDiff

lemma isMahler_matrix {A : Type*} [AddCommGroup A] (f : ℤ → Matrix ι κ A) :
    IsMahler m f ↔ ∀ i j, IsMahler m (fun x => f x i j) := by
  refine ⟨fun h i j => h.map (entryAddMonoidHom A i j), fun h => ?_⟩
  funext x; ext i j
  exact (diff_iter_map (entryAddMonoidHom A i j) m f x).symm.trans (congrFun (h i j) x)

lemma isMahler_shiftM (m : ℕ) : IsMahler m (shiftM m) := by
  rw [isMahler_matrix]
  intro i j
  exact ((isMahler_cardPoly j).shift i).congr (fun t => by rw [shiftM_apply, add_comm])

lemma IsMahler.icast {f : ℤ → Matrix ι κ ℤ} (h : IsMahler m f) (R : Type*) [Ring R] :
    IsMahler m (fun x => icast R (f x)) :=
  h.post _ (fun _ _ => by ext; simp [icast_apply])

end OAI.NumberTheory.RankCircuits.Pas
