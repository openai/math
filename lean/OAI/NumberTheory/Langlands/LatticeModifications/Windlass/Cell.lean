module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Stroke

/-!
# Cells and beams

A tag `t` in `A`, invertible in an overring `K`, zero in `R` (typically
`R=A/(t)`). A representation in split coordinates with an integral
weight basis. The input weights should be the same across cells if
they're being varied.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Step Step.Edge Gauge _root_.Matrix

structure Cell where
  A : Type
  K : Type
  R : Type
  [ringA : CommRing A]
  [ringK : CommRing K]
  [ringR : CommRing R]
  t : A
  ι : A →+* K
  inj : Function.Injective ι
  u : Kˣ
  invt : ι t = u.val
  ρ : A →+* R
  red : ρ t = 0

attribute [instance] Cell.ringA Cell.ringK Cell.ringR

namespace Cell

variable (C : Cell)

def pow (z : ℤ) : C.K := (C.u ^ z).val

@[simp] lemma pow_zero : C.pow 0 = 1 := by simp [pow]

lemma pow_add (a b : ℤ) : C.pow (a+b) = C.pow a * C.pow b := by
  simp [pow, zpow_add]

lemma pow_one : C.pow 1 = C.ι C.t := by simp [pow, C.invt]

lemma pow_nat (n : ℕ) : C.pow n = C.ι (C.t ^ n) := by simp [pow, C.invt]

lemma pow_mem {a : ℤ} (ha : 0 ≤ a) : C.pow a ∈ C.ι.range := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le ha
  exact ⟨_, (C.pow_nat k).symm⟩

end Cell

variable {n : ℕ} {E I : Type} [DecidableEq E] [Fintype I] [DecidableEq I]

/-- An integral action in the two rings. Peg action records the weights. -/
structure Beam (w : Weights n E I) (C : Cell) where
  whole : Gauge n E C.A →* Matrix I I C.A
  generic : Gauge n E C.K →* Matrix I I C.K
  map x : generic (Gauge.map C.ι x) = C.ι.mapMatrix (whole x)
  peg_law (e : E) (j : Fin n) (u : C.Kˣ) :
    generic (peg e j u) = diagonal (fun i => (u ^ w i e j).val)

lemma Stroke.diag_eq (s : Stroke n E) {R : Type} [CommRing R] (u : Rˣ) :
    s.step.diag u = peg s.wire s.shaft (u ^ (-s.spin)) := by
  apply matrix_injective
  funext f
  rw [matrix_diag, matrix_peg]
  congr 1
  funext i
  have hi : i.val < s.step.rank ↔ i = s.shaft := by
    rw [s.rank, Fin.ext_iff]
    exact Nat.lt_one_iff
  cases d : s.step.down <;> simp [hi, wire, spin, d]

namespace Beam

variable {w : Weights n E I} {C : Cell} (B : Beam w C) (s : Stroke n E)

lemma step_diag :
    B.generic (s.step.diag C.u) =
      diagonal (fun i => C.pow (-s.span w i)) := by
  rw [s.diag_eq, B.peg_law]
  congr 1
  funext i
  rw [← zpow_mul, neg_mul]
  rfl

lemma across (x : s.step.Edge C.t) (i j : I) :
    C.pow (s.span w i - s.span w j) * C.ι (B.whole (src x) i j) =
      C.ι (B.whole (dst x) i j) := by
  have h := (across_iff_diag_map C.inj C.invt).mp x.across
  replace h := congrArg B.generic h
  rw [map_mul, map_mul, B.map, B.map, B.step_diag] at h
  replace h := congrArg (fun M => M i j) h
  rw [mul_diagonal, diagonal_mul] at h
  change C.ι _ * _ = _ * C.ι _ at h
  rw [sub_eq_add_neg, C.pow_add, mul_assoc, mul_comm _ (C.ι _), h, ← mul_assoc,
    ← C.pow_add, add_neg_cancel, C.pow_zero, one_mul]

lemma whole_peg (e : E) (k : Fin n) (u : C.Aˣ) :
    B.whole (peg e k u) = diagonal (fun i => (u ^ w i e k).val) := by
  suffices C.ι.mapMatrix (B.whole (peg e k u)) = C.ι.mapMatrix
      (diagonal (fun i => (u ^ w i e k).val)) by
    ext i j
    exact C.inj (Matrix.ext_iff.mpr this i j)
  rw [← B.map, map_peg, B.peg_law, RingHom.mapMatrix_apply,
    diagonal_map (map_zero _)]
  simp only [← map_zpow]
  rfl

end Beam

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
