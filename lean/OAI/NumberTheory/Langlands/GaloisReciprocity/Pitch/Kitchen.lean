module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Magma
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CinemaAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Mantle
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spools
public import OAI.NumberTheory.Langlands.Valid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
open ArithmeticIntersections Arith


/-- Joint presentation of the pressure geometry and the physical aperture
arithmetic. Prime base `B` is primal; `E` the returned emitter. -/
structure Kitchen (B E : Base) (g : Geo) where
  k : Seat B.R g.K
  M : MountOp g.S B.R
  D : LowDeck k M g.F
  Q : Spools k M E
  κ : Skyview g

variable {B E : Base} {g : Geo}

structure Kitchen.Valid [Ambient B.R] (r : Kitchen B E g) (C : ℝ) : Prop where
  format : g.Formatted C
  sound : g.F.Sound
  nest : g.Nesting
  seat : r.k.Laws
  span : g.C.FiniteSpan
  uses : r.k.t.uses = Set.univ
  panel : r.k.PaneLaw
  mount : r.M.Valid
  deck : r.D.Good
  exposed : r.D.Exposed
  fair : r.D.Fair
  mantle : r.D.Mantle
  spools : r.Q.Valid
  sky : r.κ.Sound
  cancel : r.k.Cancel
  views : r.κ.Views r.D
  titles : HasTitles g r.k r.M
  peel : TitlePeel g r.D

/-- Produce a payload from an arithmetic presentation. -/
def Oven (P : Payload) : Prop :=
  ∀ {B E : Base} [Ambient B.R] [Full B.R] [Trimmed B.R] [B.Valid] [E.Valid],
    ∀ {I : Type} {U : UFrame I} (s : Frame U) (g : I → Geo)
      (r : ∀ i, Kitchen B E (g i)) (C : ℝ),
    U.Strong ℝ → s.Budget g → 0 < C → (∀ i, (r i).Valid C) →
      P s g (fun i => (r i).κ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
