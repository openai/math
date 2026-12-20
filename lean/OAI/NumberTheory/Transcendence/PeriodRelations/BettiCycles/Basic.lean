module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Resolution
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Relative
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Chern
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

/-!
# Properties of cycle classes in Betti cohomology

Trace/duality formula via resolution and for Thom classes; cycle
classes have the expected gauge weights; top power of c₁ on
projective space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles

open CategoryTheory AlgebraicGeometry Betti
open SFT

variable {k : Type} [Field k] {X : SchFT k} {a : ℕ}

/-- The ordinary integral class of a cycle. -/
abbrev cl (s : k →+* ℂ) (c : X.Cycles a) :
    cohom ℤ (X.pt (Sp.pt s)) (2*a) :=
  πH ℤ _ _ (c.bettiClass s c.support)

/-- Projection formula for cycle classes. -/
class Projection : Prop where
  prime {k : Type} [Field k] {X : SchFT k} [Smooth X.π] [IsProjective X.π]
      {a d D : ℕ} (hd : a + d = D)
      (dim : ∀ y, X.π.rdim y = D)
      {x : X.X} (hx : Order.coheight x = a)
      (R : (Cycles.prime x hx).Resolution d)
      (s : k →+* ℂ) (A : Type) [CommRing A] (z : cohom A (X.pt (Sp.pt s)) (2*d)) :
    compactTrace A _ D (cupH (by omega) (extendH ℤ A _ _ (cl s (Cycles.prime x hx))) z)
      = compactTrace A _ d (pullH A (R.mor.an (Sp.pt s)) _ z)
  thom {k : Type} [Field k] {X Y U : SchFT k} [IsProper X.π]
      {a d D : ℕ} (hd : a + d = D)
      (dim : ∀ y, X.π.rdim y = D)
      {i : Y ⟶ X} {j : U ⟶ X} (h : ThomPair i j a)
      (s : (Sp k).pt ℂ) (A : Type) [CommRing A] (z : cohom A (X.pt s) (2*d)) :
    compactTrace A _ D (cupH (by omega) (πH A _ _ (h.theta s A)) z)
      = compactTrace A _ d (pullH A (i.an s) _ z)
  smooth {k : Type} [Field k] {X Y U : SchFT k}
      {a : ℕ} {x : X.X} (hx : Order.coheight x = a)
      {i : Y ⟶ X} {j : U ⟶ X} (h : ThomPair i j a)
      (e : Set.range i.hom = closure {x}) (s : k →+* ℂ) :
    cl s (Cycles.prime x hx) = πH ℤ _ _ (h.theta (Sp.pt s) ℤ)

/-- Betti gauge covariance of cycle classes. -/
class Covariance : Prop where
  relative [Cell.HBFinite] {k : Type} [Field k] {X : SchFT k} [Smooth X.π] {a : ℕ}
      (c : X.Cycles a) {Z} (hz : X.CodimGE a Z) {s : k →+* ℂ} (g : BaseGauge s) :
    g.relative (X.complImm Z) (2*a) (relExtendH ℤ ℂ _ _ (c.bettiClass s Z)) =
      g.chi ^ a • relExtendH ℤ ℂ _ _ (c.bettiClass s Z)
  ordinary [Cell.HBFinite] {k : Type} [Field k] {X : SchFT k} [Smooth X.π] {a : ℕ}
      (c : X.Cycles a) {s : k →+* ℂ} (g : BaseGauge s) :
    g.ordinary X (2*a) (extendH ℤ ℂ _ _ (cl s c)) =
      g.chi ^ a • extendH ℤ ℂ _ _ (cl s c)

section

variable {M : Type} [TopologicalSpace M] {A : Type} [CommRing A]

def cupPow (x : cohom A M 2) : (n : ℕ) → cohom A M (2*n)
  | 0 => constClass M 1
  | n+1 => cupH (by omega) x (cupPow x n)

lemma cupPow_zero (x : cohom A M 2) : cupPow x 0 = constClass M 1 := rfl

lemma cupPow_succ (x : cohom A M 2) (n : ℕ) :
    cupPow x (n+1) = cupH (by omega) x (cupPow x n) := rfl

end

/-- Normalization on projective space. -/
class Normalization : Prop where
  power {k : Type} [Field k] (s : (Sp k).pt ℂ) (A : Type) [CommRing A]
      (ι : Type) [Finite ι] (n : ℕ) (h : Nat.card ι = n+1) :
    compactTrace A _ n (cupPow (extendH ℤ A _ _
      ((PSpace.rel ι (Sp k)).c1 s (PSpace.relO1 _ _))) n) = 1

end OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles
