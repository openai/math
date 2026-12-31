module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.OrbAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.AlphaAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Mosaic

/-!
# Sparse horizontal layout

The width requests collect into a festival with these features:
glint at the XP boundary, anchors among XP observations, and
coverage for batching. This is all upstairs.
The horizontal appointments for the festival are in Tender.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

open DG Emission Supply PIT Stereo Pair Illum Exchange Borealis Permafrost
open scoped Ac

set_option autoImplicit false

section

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]

/-- Grid from a pencil (even a multi-axis version would be fine). -/
structure Card (v : Hall.{0} A) where
  ι : Type
  [axes : Finite ι]
  d : ι → ℕ
  panel : Panel d
  m : Pair.Mosaic v panel

attribute [instance] Card.axes

structure Cabinet (v : Hall.{0} A) where
  Idx : Type
  [small : Finite Idx]
  card : Idx → Card v

attribute [instance] Cabinet.small

/-- Cards plus extra observations. -/
structure Desk (v : Hall.{0} A) extends Cabinet v where
  Extra : Type
  [bound : Finite Extra]
  extra : Extra → v.ix

attribute [instance] Desk.bound

variable {v : Hall.{0} A}

structure Card.Valid (c : Card v) (b : Budget) (P : Price v.cat) : Prop where
  passes : c.m.Passes
  projects : (c.m.raster.screen b).Projects P

abbrev Cabinet.desk (c : Cabinet v) {E : Type} [Finite E] (f : E → v.ix) : Desk v :=
  { c with Extra := E, extra := f }

namespace Desk

variable (d : Desk v)

abbrev Slot := (Σ c : d.Idx, (d.card c).panel.Point) ⊕ d.Extra

def idx : d.Slot → v.ix :=
  Sum.elim (fun p => (d.card p.1).m.tile p.2) d.extra

/-- Every view speaks at some common price, up to isomorphism.
We need not use any horizontal switches between these slots. -/
def Covered : Prop :=
  ∃ P, ∀ s, ∃ c : d.Idx, ∃ b, (d.card c).Valid b P ∧
    ∃ p, Nonempty (AI (v.view (d.idx s)) (v.view ((d.card c).m.tile p)))

abbrev plus {E : Type} [Finite E] (f : E → v.ix) :=
  d.toCabinet.desk (Sum.elim d.extra f)

abbrev expand (c : Cabinet v) : Desk v where
  Idx := d.Idx ⊕ c.Idx
  card := Sum.elim d.card c.card
  Extra := d.Extra
  extra := d.extra

/-- Just one card, e.g. from a buyer on Y. -/
def single (c : Card v) : Desk v where
  Idx := Unit
  card := fun _ => c
  Extra := Empty
  extra := Empty.elim

theorem single_covered {c : Card v} {b : Budget} {P : Price v.cat}
    (h : c.Valid b P) : (single c).Covered := by
  refine ⟨P, ?_⟩
  rintro (⟨_, p⟩ | z)
  · exact ⟨(), b, h, p, ⟨.refl _⟩⟩
  · exact Empty.elim z

end Desk

end

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {e : Spool f U} {π : T.Pulse}

structure Festival (x : T.X e) (y : T.Y e) (u : T.XP e π) where
  glint : Glint x.finder u.finder u.lens x.scope u.scope
  base : Desk x.hall
  yDesk : Desk y.hall
  paid : Cabinet u.hall

namespace Festival

variable {x : T.X e} {y : T.Y e} {u : T.XP e π} (F : Festival x y u)

abbrev xDesk := F.base.plus F.glint.tile
abbrev uDesk := F.paid.desk F.glint.tile'

/-- Without requiring Y coverage. E.g., the buyer could already
have a Y booth on these slots, giving an alternate batching argument. -/
structure Fair : Prop where
  xCovered : F.xDesk.Covered
  uCovered : F.uDesk.Covered
  fits : F.glint.Fits
  anchors : Anchors u (Pair.Batch.unit '' Set.range F.uDesk.idx)

structure Valid : Prop extends F.Fair where
  yCovered : F.yDesk.Covered

end Festival

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic
