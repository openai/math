module
public import OAI.NumberTheory.RankCircuits.Square.WC.Base
public import OAI.NumberTheory.RankCircuits.Place

/-!
# Venue

A central embedding splitting of the horizontal hot category with equal
length identity after reduction. Interface allowing to pass to real WC.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Square HX

set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC}
  {κH : HX.Sig G} {H : HX G κH} {t : Roof G}

structure Panels (H : HX G κH) (I : Type) where
  proj (i : I) (X : H.Obj) : X ⟶ₕ X
  natural (i : I) {X Y} (f : X ⟶ₕ Y) : (proj i Y).comp f = f.comp (proj i X)
  idem (i : I) (X) : (proj i X).comp (proj i X) = proj i X
  orthog {i j : I} : i ≠ j → ∀ X, (proj i X).comp (proj j X) = 0
  total [Fintype I] (X) : ∑ i, proj i X = Hom.id X

structure Venue (K : Type) [Field K] [NumberField K] (W : Curve C H t) where
  has (p : Nat.Primes) : ★(p) ∈ t.primes
  panels (p : Nat.Primes) : Panels H (FinEmb K p)
  red {X X'} (a : W.Bundle X X') (p : Nat.Primes) (v : FinEmb K p) (U : X.Sub) :
    (((panels p).proj v _).image (a.red ★(p) U)).dim * Module.finrank ℚ K =
      G.res t.bar * U.dim

end OAI.NumberTheory.ShaFiniteness
