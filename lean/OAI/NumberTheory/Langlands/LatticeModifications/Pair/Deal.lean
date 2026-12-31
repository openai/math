module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.House
public import OAI.NumberTheory.Langlands.AssemblyDefs

/-!
# Contact mask data

Input from arithmetic contact (P4 contact recovery, P5 detection).

Use *actual* assemblies in either slot against an atom. These are positive
at every atom in use (all widths together, with no choice of pencil yet).
Use the same axiom for exchange at a paid X-slot.

Here we use the form of kernel after all subdivisions, so it converts unions
to intersections. If one has initially a kernel killed by the corresponding
contributions, typically one uses that kernel only as an intermediate step,
then works with the actual kernel of contributions. This has the benefit that
one can see the errors, later on, just from one number per mask per pair of
atoms: the deficit from the prescribed degree.

Additionally we require a bank for the wire cuts; think of it as a rectangular
approximation guarantee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

/-- Closure operations needed on the zero-error part of a bank. -/
structure Bank.Closed (bank : Bank S) : Prop where
  top (X Y : S) : bank (⊤ : Sb (X ⊗ₒ Y)) 0
  inf {X Y : S} {U V : Sb (X ⊗ₒ Y)} : bank U 0 → bank V 0 → bank (U ⊓ V) 0
  pull {X Y X' Y' : S} {U : Sb (X ⊗ₒ Y)} (f : Mor X' X) (g : Mor Y' Y) :
    bank U 0 → bank ((f ⊗ₐ g).pull U) 0
  swap {X Y : S} {U : Sb (X ⊗ₒ Y)} :
    bank U 0 → bank ((tBraid Y X).hom.pull U) 0

structure Deal (x : Hall S) (y : Hall S) (M : Type) where
  ker (i : x.ix) (j : y.ix) : M → Sb (x.wire i ⊗ₒ y.wire j)
  mass : x.ix → y.ix → M → ℝ

/-- A masked presentation. -/
structure Offer (b : Base S) (a : S) (M : Type) where
  tgt : b.cat.ac
  arrow : M → Mor (b.w a) tgt

namespace Deal

variable {x : Hall S} {y : Hall S} {M : Type}

def swap (d : Deal x y M) : Deal y x M where
  ker j i a := (tBraid _ _).hom.pull (d.ker i j a)
  mass j i := d.mass i j

abbrev OfferAt (_d : Deal x y M) (j : y.ix) := Offer x.toBase (y.wire j) M

variable [GeneralizedBooleanAlgebra M]

structure Offered (d : Deal x y M) {j : y.ix} (Ω : M) (u : d.OfferAt j) : Prop where
  pos (i) : (x.atom i).Pos u.tgt
  assembly (i) : Assembly Ω (fun a => x.real.sub (d.ker i j a)) (d.mass i j)
    (fun a => (x.atom i).output (u.arrow a))

/-- The geometric positive lifts needed by pairing. -/
def Lifts (d : Deal x y M) : Prop :=
  ∀ j Ω, ∃ u : d.OfferAt j, d.Offered Ω u

structure Proper (d : Deal x y M) : Prop where
  bot (i j) : d.ker i j ⊥ = ⊤
  sup (i j a b) : d.ker i j (a ⊔ b) = d.ker i j a ⊓ d.ker i j b

structure Valid (d : Deal x y M) (bank : Bank S) : Prop extends d.Proper where
  lifts : d.Lifts
  swap_lifts : d.swap.Lifts
  credit (i j a) : bank (d.ker i j a) 0

/-- All goodness assumptions for pairing (besides global typeclasses and
goodness of the chosen booths). -/
structure Good (d : Deal x y M) (bank : Bank S) : Prop extends d.Valid bank where
  left : x.Good
  right : y.Good
  left_complete : LengthComplete x.coeff
  right_complete : LengthComplete y.coeff
  closed : Bank.Closed bank

end Deal

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
