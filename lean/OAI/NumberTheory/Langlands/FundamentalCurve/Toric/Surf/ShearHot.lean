module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ShearMat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Surf

/-!
# Ordinary shearing transports a pair of jets into a jet of summed depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Surf

open Polynomial Finset

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {N L D : ℕ}

lemma shift (h : N-D = L) (z : R) (y v : S) (p q j : ℕ) (s : Fin L) :
    (∑ i, fan N L D z s i • (y^(j + xpos N i.val p q) * v^i.val)) =
      (y^(j+q) * ((y^q)^(L-s.val-1) * (y^p*v)^s.val)) * (y^p*v - z • y^q)^D := by
  rw [mul_assoc, ← sweep h, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, xpos, mul_pow, ← mul_assoc, ← mul_assoc, ← pow_mul,
    ← pow_mul, ← pow_add, ← pow_add]
  congr 3
  have e : q*(N-i.val) = q*(N-i.val-1) + q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega


lemma halt (h : N-D = L) (a t z : R) (p q j : ℕ) (s : Fin L) {b l : ℕ}
    (hl : b+l < D) (he : a^p*t = z*a^q) :
    (∑ i, fan N L D z s i * (θ a (j + xpos N i.val p q) b * θ t i.val l)) = 0 := by
  let y : R[X][X] := C (here a)
  let v : R[X][X] := here (C t)
  have vanish : center (y^p*v - z • y^q) = 0 := by
    have cy : center y = a := by simp [y,here,center]
    have cv : center v = t := by simp [v,origin_here]
    have cz : center (algebraMap R R[X][X] z) = z := by simp [Polynomial.algebraMap_apply,center]
    rw [Algebra.smul_def, map_sub, map_mul, map_pow, cy, cv, map_mul, cz,
      map_pow, cy, he, sub_self]
  have lo := low (y^(j+q) * ((y^q)^(L-s.val-1) * (y^p*v)^s.val)) _ vanish hl
  rw [← shift h, finsetSum_coeff, finsetSum_coeff] at lo
  simpa only [coeff_smul, y, v, diagonal, smul_eq_mul] using lo


open scoped Kronecker

variable {A J H I m p q : ℕ}

def scald (A N J p q : ℕ) : Matrix (Fin N × Fin J) (Fin A × Fin N) R :=
  .of fun k j =>
    if (j.1.val,j.2.val) = (k.2.val + xpos N k.1.val p q,k.1.val) then 1 else 0

lemma rows (ha : A = J + m*N) (hp : p ≤ m) (hq : q ≤ m) (a t : R)
    (i : Fin N) (j : Fin J) (b : Fin H) (l : Fin I) :
    (scald (R := R) A N J p q * (ReefDFT.inject A H a 1 ⊗ₖ ReefDFT.inject N I t 1)) (i,j) (b,l) =
      θ a (j.val + xpos N i.val p q) b * θ t i l := by
  let k : Fin A := ⟨j.val + xpos N i.val p q, by
    rw [ha]; exact add_lt_add_of_lt_of_le j.isLt (xpos_le hp hq i.isLt.le)⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change ∑ u : Fin A, ∑ v : Fin N, (if (u.val,v.val) = (k.val,i.val) then (1:R) else 0) * _ = _
  simp [Prod.mk.injEq, Fin.val_inj, ite_and, inject]

  rfl

lemma scald_dead (ha : A = J + m*N) (hp : p ≤ m) (hq : q ≤ m)
    (h : N-D = L) (k : D = H + I) (a t z : R) (he : a^p*t = z*a^q) :
    (fan N L D z ⊗ₖ (1 : Matrix (Fin J) (Fin J) R)) *
      (scald (R := R) A N J p q * (ReefDFT.inject A H a 1 ⊗ₖ ReefDFT.inject N I t 1)) = 0 := by
  ext ⟨s,j⟩ ⟨b,l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simpa [Matrix.one_apply, rows ha hp hq] using
    halt h a t z p q j s (b := b) (l := l) (by omega) he

end Surf
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
