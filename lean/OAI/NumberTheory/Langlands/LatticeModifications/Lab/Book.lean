module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
public import OAI.NumberTheory.Langlands.BUP.UltraAPI

/-!
# Books: prices on bounded ultraproducts allowing boundary fares

A catalog `B : Catalog U L` selects the venues, routes, and scales. Use
`B.book` for its canonical Book. Or specify `P : Press B.C`, equivalent
conditions for forming the quotient, and get `B.print P`; by construction
the DG category is the bounded ultraproduct for `P.bup U`.

`BookLaw` records the main theorem (proof separately).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open DG Filter Topology

variable {I ι : Type}

/-- The specification of a priced bounded ultraproduct. -/
def Press.bup {C : I → DGCat.{0}} (P : Press C) (U : UFrame I) : BUP U C where
  Bulk := P.Bulk
  Neg := P.Neg

def Press.ofBUP {C : I → DGCat.{0}} {U : UFrame I} (K : BUP U C) : Press C where
  Bulk := K.Bulk
  Neg := K.Neg

variable {U : UFrame I} {L : Lab ι}
namespace Catalog

variable (B : Catalog U L) (P : Press B.C)

abbrev K := P.bup U
abbrev bup := B.K B.canon

/-- A price on the Book which recovers the fare at `z` (used on the open tube). -/
def bookPrice (z : ι → ℂ) : Price (B.K P).cat.triCat :=
  letI : Nonempty (Price (B.K P).cat.triCat) := ⟨(B.K P).nowPrice B.basePrice⟩
  Classical.epsilon fun Q =>
    ∀ X : (B.K P).pre.Obj, Tendsto (fun i => B.bid z i (X.1 i)) U.f
      (𝓝 (Q.fare ((B.K P).ob X)))

/-- The Book, with quotient conditions `P`. -/
abbrev print : Venue L where
  C := (B.K P).cat
  P := {
    price := B.bookPrice P
    χ := fun X => Classical.epsilon fun p =>
      ∀ z ∈ L.tube, (B.bookPrice P z).Z X = MvPolynomial.eval (-z) p
  }

/-- The canonical Book. -/
abbrev book : Venue L := B.print B.canon

structure InPrint (d : ℕ) (P : Press B.C) : Prop where
  stock : B.Stock d
  accepts : B.Accepts P

structure Success (d : ℕ) (P : Press B.C) : Prop where
  valid : (B.K P).Valid
  bench : (B.print P).P.Bench d
  complete {z} : z ∈ L.tube → ((B.print P).P.price z).Complete
  fare {z} : z ∈ L.ctube → ∀ X : (B.K P).pre.Obj,
    Tendsto (fun i => B.bid z i (X.1 i)) U.f (𝓝 ((B.print P).P.fare z ((B.K P).ob X)))

theorem Stock.inPrint {B : Catalog U L} {d : ℕ} (h : B.Stock d) : B.InPrint d B.canon :=
  ⟨h, B.accepts⟩

end Catalog

class BookLaw : Prop where
  success {I ι : Type} {U : UFrame I} {L : Lab ι} {B : Catalog U L}
    {d : ℕ} {P : Press B.C} : B.InPrint d P → B.Success d P

namespace Catalog.InPrint

variable [BookLaw] {B : Catalog U L} {P : Press B.C} {d : ℕ} (h : B.InPrint d P)
include h

theorem valid : (B.K P).Valid := (BookLaw.success h).valid

theorem bench : (B.print P).P.Bench d := (BookLaw.success h).bench

theorem complete {z} (hz : z ∈ L.tube) : ((B.print P).P.price z).Complete :=
  (BookLaw.success h).complete hz

theorem fare {z} (hz : z ∈ L.ctube) (X : (B.K P).pre.Obj) :
    Tendsto (fun i => B.bid z i (X.1 i)) U.f (𝓝 ((B.print P).P.fare z ((B.K P).ob X))) :=
  (BookLaw.success h).fare hz X

end Catalog.InPrint

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
