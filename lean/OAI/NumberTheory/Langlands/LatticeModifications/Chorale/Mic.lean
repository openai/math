module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Spectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound.SoundRAM

/-!
# Tangent certification

Picks up packet ascents on a slit spectrum. The pressure lemma
here is stated as a predicate for staging the proof; its hypothesis
is that the month's requests for calibration and cost tags can be met.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open CategoryTheory.Langlands

open Filter Set
open scoped Topology

set_option autoImplicit false

open Lucent Crystal Crystal.Singer
open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, TauDepth (C i)]
  [Serre.Available.{u}] {ι S : Type} [Fintype ι]

omit [∀ i, TauDepth (C i)] in
lemma sub_fsup {α : Type*} (a : Sound U) {x : ∀ i, C i} (t : Finset α) (f : α → ∀ i, Sb (x i)) :
    a.sub (fun i => t.sup fun k => f k i) = t.sup fun k => a.sub (f k) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact a.sub_bot
  | insert k t _ ih =>
    simp only [Finset.sup_insert, ← ih]
    exact a.sub_sup (f k) (fun i => t.sup fun l => f l i)

/-- Paid layer at tangency, in the unit spectrum band. -/
structure Mic (U : UFrame I) (c : I → Ac.{0}) [∀ i, Abel (c i)] [∀ i, Measured (c i)]
    [∀ i, TauDepth (c i)] (ι S : Type) [Fintype ι] where
  obj : ∀ i, c i
  sound : Sound U
  spec : (S → ℝ) → Spectrum (sound.shutter obj) ι
  pool : Set (ι → ℝ)
  amount : ℝ

namespace Mic

variable (X : Mic U C ι S) (s : S → ℝ)

abbrev Cut := Sb (X.sound.base X.obj)

abbrev Raw := ∀ i, Sb (X.obj i)

abbrev read : X.Raw → X.Cut := X.sound.sub

abbrev layer (h : ℝ) := (X.spec s).plane 0 h

abbrev high := X.layer s 1

abbrev low := X.layer s 0

abbrev free := (X.spec s).mask X.poolᶜ

def mass := (X.spec 0).μ.real X.pool

def Fee (d : X.Cut) := d ∈ Icc (X.free 0) (X.high 0)

def cost (d : X.Cut) := (X.spec 0).cost d X.pool

def voice (D : Stencil ι) : Voice U C S where
  obj := X.obj
  sound := X.sound
  unit := X.sound.unit
  amount := X.amount
  cues :=
    { high := X.high
      seek := fun t a => X.layer t (a+D.step)
      given := fun t a => D.neighbors.sup fun r => (X.spec t).plane r.1 (a+r.2)
      base := X.low 0 }

def FitsStencil (D : Stencil ι) :=
  ∀ r ∈ D.neighbors, ∀ x ∈ X.pool, r.2 ≤ r.1 ⬝ᵥ x

structure Ready : Prop where
  measurable : MeasurableSet X.pool
  mass_pos : 0 < X.mass
  pos : 0 < X.amount

variable [Fintype S]

structure Pure : Prop extends X.Ready where
  anti {s t : S → ℝ} : s ≤ t → ∀ {r}, MeasurableSet r →
    (X.spec t).mask r ≤ (X.spec s).mask r
  strict {t} : 0 ≤ t → X.low 0 ⊓ X.high t = X.low t
  rate (t) : (X.spec t).μ.real X.pool = decay t * X.mass

structure Paid (ω : ℝ) (b : I → Tempo) (d : X.Cut) : Prop extends X.Ready where
  eqn : X.mass = X.amount * ω
  fee : X.Fee d
  width (i) : X.sound.width i = (b i).w

end Mic

structure Cast (U : UFrame I) (c : I → Ac.{0}) [∀ i, Abel (c i)] [∀ i, Measured (c i)]
    [∀ i, TauDepth (c i)] [∀ i, StarTensor (c i)] (n ι S : Type) [Fintype ι] where
  b : I → Tempo
  X : n → Mic U c ι S
  Y : n → Mic U c ι S
  Z : Mic U c ι S
  x : ∀ j, (X j).Cut
  y : ∀ j, (Y j).Cut
  z : Z.Cut
  send : ∀ j i, Mor (Z.obj i) ((X j).obj i ⋆ₒ (Y j).obj i)

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] {n : Type}
  [Fintype n] [Fintype S]

namespace Cast
variable (H : Cast U C n ι S)

def band (A B : Stencil ι) : Band U C n S where
  b := H.b
  X j := (H.X j).voice A
  Y j := (H.Y j).voice B
  Z := H.Z.voice default
  send := H.send

def CanSing (d : ℕ) (ω : ℝ) :=
  ∀ Q : Program S, ∃ A B, (∀ j, (H.X j).FitsStencil A) ∧ (∀ j, (H.Y j).FitsStencil B) ∧
    ∃ m ∈ Icc 1 (1+Q.ε), ∃ c, (H.band A B).Sings d Q c (m * ω)

structure Exam (ω R : ℝ) : Prop where
  valid : ∀ᶠ i in U.f, (H.b i).Valid
  px (j) : (H.X j).Pure
  py (j) : (H.Y j).Pure
  fast (j) : (H.X j).Paid ω H.b (H.x j)
  slow (j) : (H.Y j).Paid ω H.b (H.y j)
  whole : H.Z.Paid (ω * R) H.b H.z
  test (j) : (H.X j).sound.Test (H.Y j).sound H.Z.sound
    (fun i => (H.send j i).staram) (H.x j) (H.y j) H.z

end Cast

def Pressure :=
  ∀ {I : Type u} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    [∀ i, TauDepth (C i)] [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)]
    [∀ i, TailTensor (C i)] [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    [∀ i, Subsingleton (Eval (C i))]
    {U : UFrame I} {ι S : Type} [Fintype ι] [Fintype S] [Nonempty S]
    [Serre.Available.{u}] {ω d}, 0 < ω →
  ∀ {n : Type} [Fintype n] [Nonempty n] (H : Cast U C n ι S)
    {R t}, 1 ≤ R → R ≤ (1+t.δ) ^ (d * Fintype.card S) → Tame.{u} d (Fintype.card S) t →
    H.Exam ω R → H.CanSing d ω →
    Pass t (fun j => (H.X j).cost (H.x j)) (fun j => (H.Y j).cost (H.y j)) (H.Z.cost H.z)

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
