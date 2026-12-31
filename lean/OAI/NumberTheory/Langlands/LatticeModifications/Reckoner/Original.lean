module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Shooting

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open scoped Ac WindowOp
open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {g : Foundry B S} {s : g.Shop} {l : S.Scope p} {H : Fleet B.rates p}
variable {m : Actual B p} (h : m.Warranty s l H) (r : (m.script S).Record)

/-- The book, integral (actual formal systems of windows). -/
abbrev revenue : Book (FB m.R.C.op) Badge :=
  (h.plate.actor.chart r).book.map (m.toPodium.speaker h.polished.back)

/-- Basis library, on neutral wires. Opposite systems and ribbon.
The zoom at this inventory gives a Sigil for each Badge. -/
abbrev basis (g : Foundry B S) (t : Tray) : Book B.N.op Badge :=
  ((B.lib S).op.tensor g.ribbon).zoom t.badgeZoom

/-- Ambient book on which we'll find the revenues as a quotient. -/
abbrev reserves :=
  ((basis g r.tray).map m.toPodium.wire).map (m.toPodium.speaker h.polished.back)

/-- Transfer. -/
abbrev claim (A : Badges) : Mor ((reserves h r).v A) ((revenue h r).v A) :=
  (m.toPodium.speaker h.polished.back).map ((h.plate.actor.chart r).π A)

/-- Unscaled word ambient, evaluation direction. -/
abbrev course (A : Badges) : FB m.R.C :=
  m.toPodium.cast (B.wire S (shade r A))

/-- System giving evaluation. -/
abbrev seed (A : Badges) : Sb (gen m.R.C (course r A)) :=
  r.plan (shade r A)

/-- Take annihilator (opposite subobject) of the evaluation **ribboned**. -/
abbrev orthogonal (A : Badges) {w : ℝ} (E : Sb (win w (course r A))) :
    Sb (win w ((reserves h r).v A)) :=
  (m.toPodium.pad (g.ribbon.v (shade r A)).unop E).op

/-- Ribbon rank. -/
abbrev factor (A : Badges) :=
  (B.fuel S).ribbon (shade r A)

/-- Physical juxtaposition, before any ribbon. -/
abbrev stack (A D J : Badges) : Mor (course r A ⊗ₒ course r D) (course r J) :=
  ((B.lib S).map m.toPodium.cast).mul (shade r A) (shade r D) (shade r J)

abbrev combined (A D J : Badges) (w : ℝ) : Sb (win w (course r J)) :=
  ((win w).map (stack r A D J)).push
    ((genRed w (seed r A)).tensor (genRed w (seed r D)))

/-- Authenticity of the positive book at this record. -/
structure Original : Prop where
  -- The setting
  library (X) : (B.lib S).Strong X
  ribbon (X) : g.ribbon.Strong X
  positive (A) : 0 < factor r A
  ribbon_rank (A) :
    len m.R.C (win 1 (m.toPodium.cast (g.ribbon.v (shade r A)).unop)) = factor r A
  ambient : reserves h r = (basis g r.tray).map (Low.flip m.toPodium.cast)
  zoom {A D J : Badges} : CatWords A D J → CatWords (shade r A) (shade r D) (shade r J)
  -- Actual positive products
  products : (revenue h r).Valid r.tray.badges
  splits : (revenue h r).Separates r.tray.badges
  epi (A) : A ⊆ r.tray.badges → (claim h r A).SplitEpi
  juxtaposition : Book.IsHom r.tray.badges (reserves h r) (revenue h r) (claim h r)
  -- Literal duals through full windows
  dual (A) (w) : A ⊆ r.tray.badges → 0 < w →
    ((win w).map (claim h r A)).ker =
      orthogonal h r A (genRed w (seed r A))
  rank (A w) : 0 < w → rk (genRed w (seed r A)) = w * rk (seed r A)
  volume (A) (w) : A ⊆ r.tray.badges → 0 < w →
    len m.R.C.op (win w ((revenue h r).v A)) = w * (factor r A * rk (seed r A))
  adjust (A) (w) (E E' : Sb (win w (course r A))) : 0 < w →
    gap (orthogonal h r A E) (orthogonal h r A E') =
      factor r A * gap E' E
  swap (A) (w) (E E' : Sb (win w (course r A))) : 0 < w →
    orthogonal h r A (E ⊔ E') = orthogonal h r A E ⊓ orthogonal h r A E'
  empty (A w) : 0 < w → orthogonal h r A (w := w) ⊥ = ⊤

  -- Before ribbon pad
  pre {A D J : Badges} : CatWords A D J → J ⊆ r.tray.badges →
    (stack r A D J).IsIso ∧
    (∀ w, genRed w (seed r J) ≤ combined r A D J w) ∧
    (Disjoint A.slots D.slots → ∀ w, genRed w (seed r J) = combined r A D J w)
  -- Spark interface at every reading, thus also the fiscal one
  width (w) : 0 < w → (h.plate.win.locker w).gear.c.W = w
  seed_spark (A w) : (h.tape.spark r w).seed A = seed r A
  factor_spark (A w) : ((h.tape.spark r w).stamp A).factor = factor r A
  stamp (A w) (E : Sb (win (h.plate.win.locker w).gear.c.W (course r A))) :
    ((h.tape.spark r w).stamp A).sp E = orthogonal h r A E
  send (A w) :
    (h.plate.win.locker w).gear.c.ev.map ((h.tape.spark r w).send A) =
      (win (h.plate.win.locker w).gear.c.W).map (claim h r A)

section Epoch

open Filter Lander

variable {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
variable (a : Shooting h.tape U y)

/-- This year's book is precisely at the authoritative inventory and dual-certified.
The `series` Spark, which the paid reader uses, agrees down to the data. -/
structure Recorded (i : I) : Prop where
  sound : (a.m i).Sound
  tray : (a.m i).tray = a.d.tray i
  back : a.back i = a.m i
  original : Original h (a.m i)
  series : HEq (a.series i) (h.tape.spark (a.m i) (a.e i))

end Epoch

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
