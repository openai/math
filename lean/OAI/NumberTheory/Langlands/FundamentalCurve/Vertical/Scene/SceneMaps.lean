module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatChange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact

/-!
# Map-side and pairwise properties
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
  {L M : T.Level} {a b : Mode}

namespace Scene

variable (S : Scene x L a) (U : Scene y M b)

/-- For maps out of S: equality of effects on wire cuts and lines
guarantees unique based isomorphism. Thus in particular `Tracks` lifts
are unique up to unique based iso (see also `Tracks.seq`). -/
def Rigid : Prop :=
  ∀ {R : Arith} {F : TFun B.R.N R.B} (f g : BasedTMap S.F F),
    (∀ ⦃X⦄ (p : (S.bundle X).Cut), f.cut p = g.cut p) →
    (∀ i, f.unitForm (S.line i) = g.unitForm (S.line i)) →
    Nonempty (f.Iso g) ∧ Subsingleton (f.Iso g)

/-- Vertical motion acts trivially on horizontals, with specified
comparison on wires. -/
def VerticalFixed : Prop :=
  ∀ (z : T.Z) (f : BasedTMap S.F S.F),
    S.Tracks S le_rfl le_rfl (.motion (T.here x z)) f →
    ∃ i : TI (S.seat.i.seq f.cT) S.seat.i,
      ∀ X, (i.app (S.seat.wire X)).hom ≫ₐ (S.seat.ciso X).hom =
        f.c.map (S.seat.ciso X).hom ≫ₐ (f.ciso X).hom

structure Lifts (hl : L ≤ M) (ha : a ≤ b) (m : Move T x y) : Prop where
  map : ∃ f, S.Tracks U hl ha m f
  strong : m.shift = 1 →
    ∃ f : BasedMap S.F U.F, S.Tracks U hl ha m f.toBasedTMap ∧ f.CutExact ∧ f.Strong
  horizontal {f} : S.Tracks U hl ha m f → Nonempty (Seat.Change S.seat U.seat f)


/-- Factorization of motion lifts through level L. -/
def Descends : Prop :=
  ∀ (u v : I → T.Z),
    (∀ i, TimeGroup.map L.proj (u i) = TimeGroup.map L.proj (v i)) →
    ∀ f, S.Tracks S le_rfl le_rfl (.motion u) f → S.Tracks S le_rfl le_rfl (.motion v) f

/-- Fullness and essential surjectivity where applicable between the
different categories over a fixed level and set of axes.
(Faithfulness by rank/degree.) -/
def Opens (V : Scene x L b) : Prop :=
  ∀ (ha : a ≤ b) (f : BasedTMap S.F V.F),
    S.Tracks V le_rfl ha .id f →
    f.g.Full ∧ f.g.EssSurj ∧ f.bundleAF.Full

/-- Common negative twist bringing a list of bundles from V inside V⁻.
`Form.rep` is any bundle representing the indicated form (thus
isomorphism in the coherent category suffices). -/
def Common (S : Scene x L .loss) (V : Scene x L .all) : Prop :=
  ∀ f : BasedTMap S.F V.F,
    S.Tracks V le_rfl (Mode.le_all _) .id f →
    ∀ list : List V.R.Bundle, ∃ i : Label x L .all, i.pat ≤ 0 ∧
      ∀ X ∈ list, ∃ Z : S.R.Bundle,
        Nonempty (IsoA (f.c Z.obj) (V.line i +ᵥ X.form).rep.obj)

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
