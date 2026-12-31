module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Banquet

/-!
# Ink at ordinary angles

Thus e.g. `((a.plain j g t).bounty n).income i k e`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply _root_.Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

namespace Album

variable {b : Album x U}

variable {a a' : b.Snap}

namespace Snap

open Wall

variable {q : l.Quake} {h : q.SoundWave} {A : Ordnance (q.form h)}
    (a) (j : ℕ) (g : Face) (t : q.Table h A)

abbrev joint : a.Photo where
  j := j
  g := g
  B := t.forecourt
  stage := t.joint g (a.t.sched.paint g)

abbrev plain : a.Photo where
  j := j
  g := g
  B := t.forecourt
  stage := t.plain g (a.t.sched.paint g)

variable {border : Legend.Patch l}

theorem plain_eq (w : t.Worthy border) (ho : q.shape.Ordinary) :
    a.plain j g t = a.joint j g t :=
  congrArg _ (w.plain ho g _)

end Snap
end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Author
