module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Line
public import OAI.NumberTheory.Transcendence.MixedTate.BG.Aff
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Local

/-!
# Local conditions on presheaf complexes

* Rational étale acyclicity.
* Finite tests on affine smooth schemes for locality.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.DAgm

open CategoryTheory AlgebraicGeometry Opposite
open MixedTate.BG Cx

variable {k : Type} [Field k]

/-- Every cohomology class dies étale locally after rationalization.
Precisely, every point has an étale neighborhood on which the class
vanishes up to multiplication by a nonzero integer. This is our
formulation of "locally ℚ-acyclic" on integral presheaf complexes.
For complexes of ℚ-vector spaces this reduces to local acyclicity. -/
def IsEtaleZero (P : (SmFT k)ᵒᵖ ⥤ Cx) : Prop :=
  ∀ (X : SmFT k) (i : ℤ) (x : (P.obj (op X)).H i) (p : X.X),
    ∃ (Y : SmFT k) (f : Y ⟶ X) (q : Y.X) (n : ℕ),
      Etale f.base.hom ∧ f.base.hom q = p ∧ n ≠ 0 ∧ n • (P.map f.op).H i x = 0

/-- Finite criterion for computing DA Hom from cells on affines
by raw cohomology into the presheaf. -/
structure IsAffineLocal (P : (SmFT k)ᵒᵖ ⥤ Cx) : Prop where
  rat (A : Aff k) : (P.obj (op A.sp)).HasRatH
  empty (A : Aff k) [Subsingleton A.R] : (P.obj (op A.sp)).Acyclic
  nis (p : Patch k) :
    IsCart (P.map p.i.sp.op) (P.map p.f.sp.op) (P.map p.g.sp.op) (P.map p.j.sp.op)
  gal (p : GalCover k) :
    Cell.GalExact P p.f.sp (fun i => (p.σ i).sp)
  line (A : Aff k) :
    (P.map (SmFT.fst A.sp (SmFT.line k)).op).Qiso

end OAI.NumberTheory.Transcendence.DAgm
