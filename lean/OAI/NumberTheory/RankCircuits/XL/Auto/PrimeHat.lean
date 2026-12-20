module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Dpos

/-!
# Frobenius partition

The adelic integral unit equal to q away from q and 1 at q.
Compatibility with positive-normalized determinant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


/-- Unit equal to q away from q and 1 at q. -/
def primeHat (q : Primes) : UnitHat :=
  fun l => if h : l = q then 1 else (padic_isUnit_prime h).unit

@[simp] lemma primeHat_self (q : Primes) : primeHat q q = 1 := by simp [primeHat]

@[simp] lemma primeHat_ne {q l : Primes} (h : l ≠ q) :
    (primeHat q l : ℤ_[l]) = q.val := by simp [primeHat,h]

lemma primeHat_res {q : Primes} {N : ℕ} [NeZero N] (h : ¬ q.val ∣ N) :
    (UnitHat.res N (primeHat q) : ZMod N) = q.val := by
  rw [UnitHat.val_res]
  apply ZHat.cut_ext
  intro l
  rw [ZHat.cut_res, UnitHat.val_apply, map_natCast]
  rcases eq_or_ne l q with rfl|e
  · have : Subsingleton (ZMod (l.val ^ N.factorization l.val)) := by
      rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero]
      infer_instance
    exact Subsingleton.elim ..
  rw [primeHat_ne e, map_natCast]

/-- Unit q as a rational. -/
def primeRat (q : Primes) : ℚˣ :=
  Units.mk0 q.val (by exact_mod_cast q.property.ne_zero)

@[simp] lemma val_primeRat (q : Primes) : (primeRat q : ℚ) = q.val := rfl

lemma primeRat_pos (q : Primes) : 0 < (primeRat q : ℚ) := by
  rw [val_primeRat]
  exact_mod_cast q.property.pos

@[simp] lemma fieldUnit_primeRat (q : Primes) :
    fieldUnit q (primeRat q) = uniformizer q := by ext; simp

lemma kinUnit_primeHat {q l : Primes} (h : l ≠ q) :
    kinUnit l (primeHat q l) = fieldUnit l (primeRat q) := by ext; simp [h]

variable (q : Primes)

/-- Top-left q. -/
def QG.primeA : QG := QG.diagA q.val (primeRat_pos q)

/-- Bottom-right q. -/
def QG.primeD : QG := QG.diagD q.val (primeRat_pos q)

@[simp] lemma QG.primeA_m : (primeA q).m = GL2.diagA (primeRat q) := rfl

lemma qrat_primeA (l : Primes) :
    qrat l (QG.primeA q) = GL2.diagA (fieldUnit l (primeRat q)) :=
  qrat_diagA ..

@[simp] lemma QG.primeD_m : (primeD q).m = GL2.diagD (primeRat q) := rfl

lemma qrat_primeD (l : Primes) :
    qrat l (QG.primeD q) = GL2.diagD (fieldUnit l (primeRat q)) :=
  qrat_diagD ..

lemma qrat_primeScalar (l : Primes) :
    qrat l (QG.scalar (primeRat q)) = GL2.scalar (fieldUnit l (primeRat q)) :=
  qrat_scalar ..

lemma irat_primeA :
    irat (QG.primeA q) =
      hereG q (GL2.diagA (uniformizer q)) * ig (KA.diagA (primeHat q)) := by
  apply GA.ext
  intro l
  rw [evG_irat, qrat_primeA]
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h, kinUnit_primeHat h]

lemma hereG_diagA_uniformizer :
    hereG q (GL2.diagA (uniformizer q)) =
      irat (QG.primeA q) * (ig (KA.diagA (primeHat q)))⁻¹ := by
  rw [irat_primeA, mul_inv_cancel_right]

@[simp] lemma dpos_diagA_uniformizer :
    dpos (hereG q (GL2.diagA (uniformizer q))) = (primeHat q)⁻¹ := by
  simp [hereG_diagA_uniformizer]

@[simp] lemma drat_diagA_uniformizer :
    drat (hereG q (GL2.diagA (uniformizer q))) = primeRat q := by
  simp [hereG_diagA_uniformizer]

lemma irat_primeD :
    irat (QG.primeD q) =
      hereG q (GL2.diagD (uniformizer q)) * ig (KA.diagD (primeHat q)) := by
  apply GA.ext
  intro l
  rw [evG_irat, qrat_primeD]
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h, kinUnit_primeHat h]

lemma hereG_diagD_uniformizer :
    hereG q (GL2.diagD (uniformizer q)) =
      irat (QG.primeD q) * (ig (KA.diagD (primeHat q)))⁻¹ := by
  rw [irat_primeD, mul_inv_cancel_right]

@[simp] lemma dpos_diagD_uniformizer :
    dpos (hereG q (GL2.diagD (uniformizer q))) = (primeHat q)⁻¹ := by
  simp [hereG_diagD_uniformizer]

@[simp] lemma drat_diagD_uniformizer :
    drat (hereG q (GL2.diagD (uniformizer q))) = primeRat q := by
  simp [hereG_diagD_uniformizer]

lemma irat_primeScalar :
    irat (QG.scalar (primeRat q)) =
      hereG q (GL2.scalar (uniformizer q)) * ig (KA.scalar (primeHat q)) := by
  apply GA.ext
  intro l
  rw [evG_irat, qrat_primeScalar]
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h, kinUnit_primeHat h]

lemma hereG_scalar_uniformizer :
    hereG q (GL2.scalar (uniformizer q)) =
      irat (QG.scalar (primeRat q)) * (ig (KA.scalar (primeHat q)))⁻¹ := by
  rw [irat_primeScalar, mul_inv_cancel_right]

@[simp] lemma dpos_scalar_uniformizer :
    dpos (hereG q (GL2.scalar (uniformizer q))) = (primeHat q ^ 2)⁻¹ := by
  simp [hereG_scalar_uniformizer]

@[simp] lemma drat_scalar_uniformizer :
    drat (hereG q (GL2.scalar (uniformizer q))) = primeRat q ^ 2 := by
  simp [hereG_scalar_uniformizer]

end OAI.NumberTheory.RankCircuits.XL.Auto
