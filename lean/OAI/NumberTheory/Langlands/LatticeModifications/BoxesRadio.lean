module

public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxUpper
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet

/-!
# Countable broadcast

For mean pressure: common countable family of probes generating
a fixed stand offer at every scalar vocalist. Cost and accuracy needn't
be uniform across the probes or the choice needed for a given accuracy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

namespace OrderSheet

variable {I : Type*} {S : I → Type*} {A : Type*} {U : UFrame I}
variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
variable (B : OrderSheet U S A)

structure Broadcasts (D : Set (Σ i, S i)) (h : ℝ) (tests : Set (Set (Σ i, S i))) : Prop where
  writes : ∀ t ∈ tests, B.writes t
  hears (a) : (∀ t ∈ tests, B.take (t.indicator fun _ => h) ≤ a) → B.Clear a D h

end OrderSheet

universe u

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    [Serre.Available.{u}]

def Fleet.Radio (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} {U : UFrame I} [U.CI] {y : ℕ → S.QuakeShape}
  {r : Station I l y} (P : Reserve) {v : Viewport U} {A : Badges}
  {Z} {b : Stand r.v Z} {z}
  (_ : ∃ δ > 0, ∀ᶠ i in U.f, δ ≤ v.width i)
  (_ : r.Valid U A) (_ : b.Good U r.v0.tariff)
  (_ : b.Staffed r A U) (_ : z ∈ Crystal.wing b.cone)
  (h : ℝ),
  let jobs := b.jobs r A v.width z
  ∃ tests : Set (Set (Σ i, r.poses A i)),
    tests.Countable ∧
    (∀ t ∈ tests, t ⊆ jobs) ∧
  ∀ {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  (D : ∀ i, Vox R p (C i)) (_ : ∀ i, f.has (D i)),
  let c := r.capsule D (f.gears S.chassis) P A
  ∀ hc : c.Valid U, (c.book hc v).book.Broadcasts jobs h tests

end OAI.NumberTheory.Langlands.LatticeModifications
