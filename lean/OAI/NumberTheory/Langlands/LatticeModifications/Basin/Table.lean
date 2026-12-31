module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskEntry
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style

/-!
# Setting the table

We set up entries at a common arithmetic level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Basin
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas Dusk Solo Couture Twilight

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]

structure Table (W : Palace S) (T : Tower W.B) [T.ProductLaws] (I : Type) where
  watch : Watch W T
  entry : I → Entry W T
  level : T.Lock
  dress : RankDress level.unary.op W.M

namespace Table

variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]
  {I : Type} (z : Table W T I)

abbrev donor (i : I) : Solo.Donor W where
  p := (z.entry i).donor.p
  strong := (z.entry i).strong
  e := (z.entry i).donor.eval
  l := (z.entry i).l

abbrev seat : Seat W := ⟨z.level.unary, z.dress⟩

abbrev turn (i) : z.seat.sys.Emb (z.donor i).out.sys :=
  (z.watch.sheet (z.entry i).donor).still.comp z.level.unarySub.incl

abbrev lineup (a : S.QuakeShape)
    (n : ∀ i s, Neutral (z.entry i).l.perm (a.profile s).word) :
    Billet.Lineup W I where
  donor := z.donor
  seat := z.seat
  turn := z.turn
  a := a
  neutral := n

/-- Line up for an activating style at every row. -/
abbrev walk (s : Style S) (h : ∀ i, s.Ready (z.entry i).l) :
    Billet.Lineup W I :=
  z.lineup s.a fun i b => by
    cases b
    · exact (h i).neutral
    · simp only [FieldSetup.QuakeShape.profile, ← s.a.arr_eq (h i).ordinary]
      exact (h i).neutral

end Table

variable {W : Palace S} {T : Tower W.B} [T.ProductLaws] {I : Type}

abbrev galTable (watch : Watch W T) (entry : I → Entry W T)
    (dress : RankDress (gal W T).unary.op W.M) :
    Table W T I := ⟨watch, entry, gal W T, dress⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Basin
