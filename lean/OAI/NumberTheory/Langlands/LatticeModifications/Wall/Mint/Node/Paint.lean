module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI
public import OAI.NumberTheory.Langlands.AG.EO.Euler

/-!
# Polynomial expressions in EO

A criterion on a clopen for a part of an operation to be given by
a polynomial in first Chern classes (possibly times one Euler factor).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG _root_.CategoryTheory Space locus

variable {k : Type} [Field k]

/-- A realization of lines on a test profile. -/
def Swatch {X : Node k} {ι : Type} (L : ι → ELine X.gd)
    {T : Space k} (t : EO.Profile X.gd T)
    (M : ι → ELine (GD.discrete T)) : Prop :=
  ∀ i, Nonempty (((M i).pull (GD.pairToDiscrete t.cover)).sheaf ≅ ((L i).pull t.map).sheaf)

variable [ChowBM k] [Biv (Space k)] [Orientation k]

structure Paint (X : Node k) (U : Set X.space.Pt) (j : ℕ) (α : X.E)
    {ι : Type} (L : ι → ELine X.gd) (P : MvPolynomial ι ℚ) : Prop where
  stable : X.gd.Stable U
  clopen : IsClopen U
  full : U ⊆ X.cap
  homogeneous : P.IsHomogeneous j
  eval {T} (t : EO.Profile X.gd T) (inside : t.Cut U Set.univ)
      {s} (e : t.Cut X.cap s) {M} (hm : Swatch (X := X) L t M) :
    Op.post (t.act e (EO.part j α)) (incl s) (Category.comp_id _) =
      MvPolynomial.aeval (fun i => c1 (M i).val) P

structure Print (X : Node k) (U : Set X.space.Pt) (j : ℕ) (α : X.E)
    (d : EStamp X.gd)
    {ι : Type} (L : ι → ELine X.gd) (P : MvPolynomial ι ℚ) : Prop where
  stable : X.gd.Stable U
  clopen : IsClopen U
  sub : U ∩ d.supp ⊆ X.cap
  homogeneous : P.IsHomogeneous (j-1)
  low : j = 0 → P = 0
  eval {T} (t : EO.Profile X.gd T) (inside : t.Cut U Set.univ)
      {s} (e : t.Cut X.cap s) {M} (hm : Swatch (X := X) L t M) {b} (seen : t.Sees d b) :
    t.act e (EO.part j α) =
      (MvPolynomial.aeval (fun i => c1 (M i).val) P).thenAs (eulerOn b.stamp.sec s)
        (Category.comp_id _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
