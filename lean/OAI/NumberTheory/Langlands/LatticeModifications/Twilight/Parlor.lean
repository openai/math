module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Visitor
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskPit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Multitalented

/-!
# Listening room
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]

variable [LevelPolicy T.K] [HasPicard T.K]

namespace Visitor
variable (v : Visitor W T)

/-- The recording placeholder. -/
abbrev Tape := Recording (level W T) v.d.o.sys v.d.donor.p

/-- Visitor measurement, still on the original physical pod. -/
abbrev mic (r : v.Tape) : (pit W T).Mic where
  p := v.d.donor.p
  scope := v.l
  C := v.d.o.C
  g := v.d.o.cast
  tuner := W.f.tuner
  geo := v.d.o.geo
  choir := v.d.o.choir
  vocal := v.d.o.vocal
  r := r

structure Plays (a : Watch W T) (r : v.Tape) : Prop where
  F : r.F = v.z * v.d.donor.F * v.z⁻¹
  still {X} (x : (level W T).unary.pred X) :
    r.still x = (a.sheet v.d.donor).still
      (T.D.action.act v.z ((level W T).unarySub.incl x))

end Visitor

variable [VelocityKit.{0}]

/-- A selective invitation certificate. -/
def Parlor (a : Watch W T) (wanted : Visitor W T → Prop) : Prop :=
  ∃ crowd : Set (pit W T).Mic, (pit W T).Multitalented crowd (gal W T).H ∧
    ∀ v, wanted v → ∃ r, v.Plays a r ∧ v.mic r ∈ crowd

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
