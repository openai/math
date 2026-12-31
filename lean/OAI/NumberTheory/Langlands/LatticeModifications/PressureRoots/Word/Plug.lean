module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Engraving
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire.Knot
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Gazette

/-!
# Joint pressure: incidence statement

Companion to Gazette.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Wall Shape.Rattle Filter
open scoped Flume

namespace Word

variable [Flume]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (w : Word l)

abbrev lPrice := w.rise.width w.rise.base (w.printColor false)
abbrev rPrice := w.rise.width w.rise.top (w.printColor true)

abbrev engine := l.roster w.a.slots

variable [JetOrientation w.engine.p w.engine.k w.engine.n w.engine.E]
  [ChainOrientation w.engine.p w.engine.k w.engine.n w.engine.E]
  [MarkerOrientation w.engine.p w.engine.k w.engine.n w.engine.E]
  [Crossing w.engine.p w.engine.k w.engine.n w.engine.E]

/--
Any approved Flame (ship hypothesis: automatic in unary, or
for joint Bonfire). Every Fair roll at high levels, and availability.
`roll` reads incidence via the flash, and flows with the same rig via
Engraving.over and valid. `roll` applies to Match-any independent
right ordnance.
-/
structure PlugFlame (D : Diadem w.rise) (op : D.Opens)
    (f : (D.rattle op).Flame D.A) : Prop where
  high (n : ℕ) : ∃ X : D.Rig, f.On X.cell ∧ n ≤ X.O.level
  avail : ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    (w.rise.shape w.rise.base).Fits t m ∧ (D.rattle op).dst.Fits t n ∧
      ∃ B, ∃ p : (D.rattle op).Roll D.A f.M B m n, p.Fair f
  roll {B} {m n : ℕ} [NeZero m] {p : (D.rattle op).Roll D.A f.M B m n} :
    p.Fair f → ∀ {t : ℕ}
      (k : (w.rise.shape w.rise.base).Fits t m) (k' : (D.rattle op).dst.Fits t n),
      p.Flash f k k' ∧
      ∀ (X : D.Rig) (hx : f.On X.cell), m ≤ X.O.level →
        p.Engraving w.lPrice w.rPrice w.volume (l.trace w.a.slots)
          X (w.view (op := op) f.toHdr X hx)

/-- Incidence particulars at a Diadem. -/
structure PlugCase (D : Diadem w.rise) (op : D.Opens) : Prop where
  flame (f : (D.rattle op).Flame D.A) :
    f.Ok → f.Ship → w.PlugFlame D op f
  spark : ∃ o : (D.rattle op).Spark D.A, o.Valid
  ignite (o : (D.rattle op).Spark D.A) :
    o.Valid → Nonempty ((D.rattle op).Bonfire o)
  bonfire {o : (D.rattle op).Spark D.A} (b : (D.rattle op).Bonfire o) :
    w.PlugFlame D op b.f ∧ b.f.Speed

/-- Supplement for Gazette. -/
def Plug (min : Threshold) : Prop :=
  ∀ D : Diadem w.rise, D.Fits w.tags → D.High min → ∀ op, w.PlugCase D op

end Word
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
