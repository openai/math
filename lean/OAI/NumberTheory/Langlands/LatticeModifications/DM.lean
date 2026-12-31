module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weighted.Monomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # API: Dieudonné–Manin form -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

/-- The normal form input for `thm:orbit`. A bijective semilinear operator for the `f`-th
power of Frobenius on the Laurent Witt ring over an algebraically closed field,
expressed as a matrix on column vectors, admits a basis in which its matrix is
in cyclic-block form. -/
class DM : Prop where
  normalize (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
      (n f : ℕ) (hf : 0 < f) (X : (Matrix (Fin n) (Fin n) (Laurent p k))ˣ) :
    ∃ (H : (Matrix (Fin n) (Fin n) (Laurent p k))ˣ) (M : Weighted (Fin n)),
      M.Reduced ∧
      X.val * ((Laurent.frob ^ f).toRingHom.mapMatrix H.val) = H.val * M.matrix p k

end OAI.NumberTheory.Langlands.LatticeModifications
