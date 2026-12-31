module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup
public import OAI.NumberTheory.Langlands.LatticeModifications.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Mission.Stationary

/-!
Sensor and ordinary saturation demands. Includes testing after hue extension at any unary subface.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup

open ArithmeticIntersections Arith Supply Wall Filigree Solo
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}
variable (L : Lineup W R)

abbrev Hydrated (f : Face) (X : Col → S.clock.Color) := Legation.Hydra (L.pack f X).row f

abbrev Pose := ∀ d, (peak (L.g d)).String false

def Sees (f : Face) (X : Col → S.clock.Color) (pose : L.Pose) (y : MGL.AutoSpace S.n F) {t}
    (φ : Broadcast S W.bg L.seat.sys f t) (d : R) : Prop :=
  ∃ z : (peak (L.g d)).Pair,
    z.string false = pose d ∧ z.label = y ∧
    ∃ C, φ.Screen (Mission.stationary (L.turn d) (L.t X d)) (fun _ _ => z) C

def Light (f : Face) (X : Col → S.clock.Color) (pose : L.Pose) (y : MGL.AutoSpace S.n F) : Prop :=
  ∀ d e, ∃ t φ, L.Sees f X pose y (t := t) φ d ∧ L.Sees f X pose y φ e

def Sip (h : Face) (X : Col → S.clock.Color) (j : Face) (z : Col → S.clock.Color) : Prop :=
  ∃ (f : Face) (c : Col) (y : S.clock.Color),
    f ⊆ h ∧ f.slots = {c.1} ∧ c ∉ f ∧
    S.clock.RatLen y ∧ (∀ i, y i ∈ Set.Ioo 0 (1 / 2)) ∧
    S.clock.Strict (L.a.order false) y ∧
    j = insert c f ∧ (∀ b ∈ f, z b = X b) ∧ ∀ b ∉ f, z b = y

def Arid (h : Face) (X : Col → S.clock.Color) : Prop := ∀ j z, L.Sip h X j z → L.Hydrated j z

def Lit (h : Face) (X : Col → S.clock.Color) (pose : L.Pose) (y : MGL.AutoSpace S.n F) : Prop :=
  ∀ j z, L.Sip h X j z → L.Light j z pose y

structure Trip (h : Face) (X : Col → S.clock.Color) : Prop where
  nonempty : h.Nonempty
  colors (d : R) : ∀ c ∈ h, S.clock.Strict (L.a.order false) (X c) ∧
    S.clock.Spread (Real.log (L.donor d).p) (X c)
  arid : L.Arid h X
  hydrated : L.Hydrated h X

end OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup
