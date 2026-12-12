module

public import OAI.Analysis.Nash.AlgebraicGerms
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CompactificationFamily
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricSystems
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate

/-! # Single geometric generators for realization systems

The cohomology of a single smooth compactification supplies two presentations
of the given system, as a subquotient of a Tate twist and as a subquotient of its
endomorphism system. The relative statement retains these presentations for
every Cartesian model of the fiber and every Betti basis.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry Groups OAI.Analysis.Nash

/-- The cohomological source for all Nori systems over a rational function field. -/
def CompactificationGenerator : Prop :=
  ∀ {ι k : Type} [Fintype ι] [Field k] [Algebra (MvPolynomial ι ℚ) k]
    [IsFractionRing (MvPolynomial ι ℚ) k]
    (s : k →+* ℂ) {m : Type} [DecidableEq m] [Fintype m]
    (Y : GSys s m), IsNori s Y →
    ∃ (B : RationalPrincipalOpen ι) (M : AffineCompactification B.R) (n : ℕ) (t : ℤ),
      0 < M.d ∧ Nonempty (M.family.Frame (Fin n)) ∧
      ∀ {Z : Cell (SchFT k)} (f : Z.Along M.cell (Sp.map (B.genericHom k))) (_ : f.IsCart)
        {j : Type} [DecidableEq j] [Fintype j] (b : Z.BBasis s M.family.d j),
        let X := Z.gsys s M.family.d b
        Y.Subquotient (X.tateTwist (GSys.tate s) t) ∧ Y.Subquotient (X.tens X.dual)

/-- Archimedean generators over the algebraic closure of a parameter field. -/
def GeometricSystemGenerator : Prop :=
  ∀ {ι : Type} [Fintype ι] {x : ι → ℂ} (ai : AlgebraicIndependent ℚ x)
    {m : Type} [Fintype m] [DecidableEq m] {X : RSys (aclQ x) HT m},
    GeometricSystem (aclQ x) X →
    ∃ (B : RationalPrincipalOpen ι) (M : AffineCompactification B.R) (n : ℕ)
      (e : M.family.Frame (Fin n)) (t : ℤ),
      0 < M.d ∧
      ∀ b : M.family.Mark (Fin n) ⟨x, B.mem_of_algebraicIndependent ai⟩,
      let Y := (M.family.realization e b).restrict (aclQ x) id
      X.Subquotient (Y.tateTwist (archTate _) t) ∧ X.Subquotient (Y.tens Y.dual)

end OAI.NumberTheory.Transcendence.IteratedPeriods
