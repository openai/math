module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse.Songbook
public import OAI.NumberTheory.Langlands.LatticeModifications.WispyReader

/-!
# Measurement consensus

Choose any concourse with briefed ambient palette and valid ambient
gauge. Consider charge polynomials, at one tag, with a general
canvas-weighted class as input.

On earlier palettes (including ambient) with valid gauges, there's
a native reading on any approved deck's bare venue. Then there's a
coherent reading even as the approved deck and earlier palette vary.
It agrees with native whenever available. It's preserved on the
whole bare venue (up to isomorphism) through this network of
horizontal entry, enlargement to compatible decks, and walk.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

open Wall Wall.WT AG AG.Space
open scoped AG.Concrete LatticeModifications.Concrete

variable [VelocityKit.{0}] {W : Palace S}

abbrev Pulp.Brief.concourse {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {G : Face} {j : ℕ}
    {d : Diadem g} {k : Crown d} {c : Census} (E : P.Brief z G j k c)
    (mode : Seal.Mode) {H : ℝ} (h : 1 ≤ H) : Concourse W where
  P := P
  ambient := G
  ne t := by
    have g : _ := t.slots.trans E.slots
    rename_i R
    have a : R.slots.Nonempty := by rw [g]; simp
    simpa [Face.slots] using a
  sub := E.sub
  mode := mode
  H := H
  high := h

namespace Concourse

variable [Serre.Available.{0}] [W.Installed] [Payroll W]
  (x : Concourse W)
  {g : Rise x.P.l Unit} (z : g.Tags) (j : ℕ) {d : Diadem g} (k : Crown d) (c : Census)

abbrev Lit (G : Face) := (x.P.gauge z G).Valid

structure Program : Prop extends x.Open where
  brief : x.P.Brief z x.ambient j k c
  lit : x.Lit z x.ambient
  prod : x.P.tape.Producer (W.fleet x.P.p) (c.emblem x.P.l)
  accredited {G} (A : x.Spot G) : x.P.Accredited z G j k c x.high A.d A.m

variable [AG.Good (pt (x.P.l.roster Unit).k)]
  [MarkProper (x.P.l.roster Unit).p (x.P.l.roster Unit).k (x.P.l.roster Unit).n (x.P.l.roster Unit).E]
  [ReelBase (x.P.l.roster Unit)]

variable (i : (x.P.l.roster Unit).I) (n : ℕ) (e : ((g.shape g.base).profile i).Aux → ℕ)
    (C : Canvas d.A.D) (α : MarkCH C.rep ((g.shape g.base).profile i).word)

/-- Native reading on Lit palettes (where the gauge qualifies). -/
abbrev native : x.Assignment :=
  fun {G} A Z => feature C
    ((charged (x.P.l.roster Unit)).sign d.A (x.P.gauge z G) i n e)
    ((x.P.badge z G j k x.high A.d A.m).matinee x.mode Z) α

def Consensus :=
  x.Program z j k c ∧
  ∀ i n e C α, ∃ f : x.Assignment,
    Harmony f ∧
    ∀ {G}, x.Lit z G → ∀ A : x.Spot G, f A = x.native z j k i n e C α A

end Concourse
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
