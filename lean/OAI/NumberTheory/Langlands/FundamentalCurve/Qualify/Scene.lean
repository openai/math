module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.KeeperAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.NC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpTensor

/-!
# Generic realizations of seed expressions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


open Cardinal

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

abbrev Gate (L : ℝ) := Box L × ℝ

variable (t : Tape P L)

abbrev slot (Z : Gate L) := t.S Z.1 Z.2

def stair (Z : Gate L) := (t.trivialLabel Unit).slotK Z.1 Z.2

inductive Compat :
    (Z Z' : Gate L) → Mor (slot t Z).gen (slot t Z').gen → Prop where
  | res {I J} (w) : J ≤ I → Compat (I, w) (J, w) (t.resG I J w)
  | rad {p} (I) {w u} : p ∈ t.uses → w ≤ u →
    Compat (I, w) (I, u) (t.radSG p I w u)
  | keep {Z f} : t.uses = Set.univ → Keeper t Z.1 Z.2 f → Compat Z Z f

variable [R.NeutralTensor] (C : R.N)

abbrev out (Z : Gate L) (A : R.N) := (R.ofN (A ⊗ₒ C)).tensor (slot t Z)

def cyl (Z : Gate L) {A : R.N} (X : NC A) : (out t C Z A).Cut :=
  (tRight _).sub ((tRight _).sub X)

def bill (Z : Gate L) {A : R.N} (Y : NC A) : ℝ :=
  rk Y * (slot t Z).deg + t.mult * Z.1.moment * (R.ofN A).rd Y

def Pad.out (Z : Gate L) {A A' : R.N} (p : Pad (R.ofN A) (R.ofN A')) :
    Pad (Qualify.out t C Z A) (Qualify.out t C Z A') :=
  (p.extend (R.ofN C)).extend (slot t Z)

structure SeedJet where
  jet (Z : Gate L) {A : R.N} (Y : NC A) : (out t C Z A).Cut

variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

namespace SeedJet
variable {t C} (j : SeedJet t C) (Z : Gate L) {A : R.N}

def leaf : Leaf D A Unit → (out t C Z A).Cut
  | .fixed X => cyl t C Z X
  | .jet Y _ => j.jet Z Y
  | .step g => (tLeft _).sub (stair t Z g)

def eval (e : SeedExpr D A) : (out t C Z A).Cut := e.eval (j.leaf Z)

end SeedJet

def Crossed {t C} (j : SeedJet (R := R) (P := P) (L := L) t C)
    {A : R.N} (Y : NC A) (p : Nat.Primes) (I J : Box L) (w x y : ℝ) : Prop :=
  let V := R.ofN (A ⊗ₒ C)
  let img (H : Box L) := (P.spec p).spTensor x y V (t.S H w) (j.jet (H,w) Y)
  (V.obj ◁ₐ t.cross p I J w x y).push (img I) = img J

variable [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Jet inputs returned to the base simultaneously on a large filter. -/
structure Scene (v : Sight P D) where
  ι : Type
  F : Filter ι
  ne : F.NeBot
  big : CardinalInterFilter F (Order.succ 𝔠)
  j : ι → SeedJet t C
  valid : t.Valid
  one : (R.ofN C).rank = 1
  read (Z) {A} (e : SeedExpr D A) : ∀ᶠ i in F,
    gap ⊤ ((j i).eval Z e) = t.mult * v.col Z.1.profile (ext e)
  nat (Z) {A A'} (p : Pad (R.ofN A) (R.ofN A')) {Y} : Member D A Y →
    ∀ᶠ i in F, (j i).jet Z (p.pad Y : NC A') =
      (p.out t C Z).pad ((j i).jet Z Y)
  forward {Z Z' f} : Compat t Z Z' f → ∀ {A Y}, Member D A Y →
    ∀ᶠ i in F,
      ((R.ofN (A ⊗ₒ C)).gen ◁ₐ f).push ((j i).jet Z Y) ≤ (j i).jet Z' Y
  cross {A Y p k I J x y} (w) : Member D A Y → p ∈ t.uses → Cross p k I J x y →
    ∀ᶠ i in F, Crossed (j i) Y p I J w x y
  price (Z) {A Y} : Member D A Y → (R.ofN A).Rational Y →
    ∀ᶠ i in F, (bill t Z Y : EReal) ≤ (out t C Z A).d ((j i).jet Z Y)

attribute [instance] Scene.ne Scene.big

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
