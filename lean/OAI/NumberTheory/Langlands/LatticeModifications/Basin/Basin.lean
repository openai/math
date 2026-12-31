module

public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Endpoint
public import OAI.NumberTheory.Langlands.LatticeModifications.Place
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Stellar.DuskStellar

/-!
# Horizontal credentials at Gal and above
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Basin

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk Couture Twilight

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

-- The predicate name is intentional, for API stability:
-- Basin is the license system available at a Day.
set_option linter.dupNamespace false

/-- On a Day: any nonempty roster of entries, at a lock high enough,
has short-palette licenses jointly through the roster.
We require a Stellar Watch; the lock requirement is that it be
at least Gal. And the licenses are for a lineup formed from
a style with alignment at all drivers. -/
structure Basin (W : Palace S) [W.Excellent] (D : Daylight S) : Prop where
  above {T : Tower W.B} [T.Valid] [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K]
    {I : Type} [Nonempty I] (z : Table W T I)
    (s : Style S) (ready : ∀ i, s.Ready (z.entry i).l) :
    z.level.H ≤ (gal W T).H → z.watch.Stellar →
    Empire (z.walk s ready) s.J D
  dress {T : Tower W.B} [T.Valid] [T.ProductLaws]
    (a : Watch W T) (d : Entry W T) (L : T.Lock) :
    Nonempty (RankDress L.unary.op W.M)

variable {W : Palace S} [W.Excellent] {D : Daylight S}

/-- Gal case. -/
theorem Basin.empire (h : Basin W D)
    {T : Tower W.B} [T.Valid] [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K]
    (a : Watch W T) {I : Type} [Nonempty I]
    (d : I → Entry W T) (u : RankDress (gal W T).unary.op W.M)
    (s : Style S) (ready : ∀ i, s.Ready (d i).l) :
    a.Stellar → Empire ((galTable a d u).walk s ready) s.J D :=
  h.above (galTable a d u) s ready le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Basin
