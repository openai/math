module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Receipts

/-!
# Local stage fee ascent certificates

Common format to certify a fee packet at one chart, in one month
of requested precision. Used at the station level (in a single carrier
year) and again at the tangent.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Filter Set
open scoped Topology

set_option autoImplicit false

open Crystal.Singer
open scoped Classical

/-- Test request for a charge against slot pitches. -/
structure Charge (S : Type) where
  s : S → ℝ
  nonneg : 0 ≤ s
  δ : ℝ
  pos : 0 < δ
  gaps : Finset ℝ
  ne : gaps.Nonempty
  good : ∀ g ∈ gaps, 0 < g

variable {S : Type}

def Charge.next (q : Charge S) (k : S) : S → ℝ := Function.update q.s k (q.s k + q.δ)

def Charge.rate [Fintype S] (q : Charge S) (d : ℕ) (p : S → Pitch) :=
  decay q.s * ∏ k, (p k).cheap d q.δ q.gaps q.ne

/-- Calibration requests & error. -/
structure Drill (S : Type) where
  ε : ℝ
  pos : 0 < ε
  lt : ε < 1
  checks : Finset (Charge S)

/-- Level goals. At each score:
terminal tags must land through a ceiling. To reach the packet,
they need to allow an ascent by short steps, given neighboring calls. -/
structure Cues (S : Type) (α : Type*) where
  high : (S → ℝ) → α
  seek : (S → ℝ) → ℝ → α
  given : (S → ℝ) → ℝ → α
  base : α

universe u
variable {I : Type u} {U : UFrame I}

/-- Fee packet voice. The Sound just measures equality of cuts;
raw money denominators use `unit` here, which may differ from `sound.unit`.
`amount` packages density multiplier times a packet volume. -/
structure Voice (U : UFrame I) (c : I → Ac.{0}) [∀ i, Abel (c i)] [∀ i, Measured (c i)]
    [Serre.Available.{u}] (S : Type) where
  obj : ∀ i, c i
  sound : Sound U
  cues : Cues S (Sb (sound.base obj))
  unit : I → ℝ
  amount : ℝ

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [Serre.Available.{u}]

namespace Voice
variable (X : Voice U C S)

abbrev Raw := ∀ i, Sb (X.obj i)

def Dock (s : S → ℝ) (t : X.Raw) := X.sound.sub t ≤ X.cues.high s

structure Lift (ε : ℝ) (s : S → ℝ) (t : X.Raw) : Prop where
  dock : X.Dock s t
  rises : ∀ a ∈ Icc 0 (1-ε), X.cues.seek s a ≤ X.sound.sub t ⊔ X.cues.given s a

variable [Fintype S] [∀ i, TauDepth (C i)] {L : I → Type} [∀ i, Fintype (L i)]

/-- Charge certificates through requested precision. -/
def Cal (d : ℕ) (D : Drill S) (g : I → ℝ) (p : Pitches L S) :=
  ∀ q ∈ D.checks, ∃ (t : X.Raw) (v : S → X.Raw),
    X.Lift D.ε q.s t ∧
    (∀ k, X.Dock (q.next k) (v k)) ∧
    ∀ᶠ i in U.f,
      crown ((Finset.univ.sup fun k => v k i).proj.push (t i)) ≤
        X.unit i * (X.amount * g i) *
          ∑ l : L i, ((1 + D.ε) * q.rate d (p i l))

end Voice

/-- Grain and sticker labels. -/
structure Roll (I : Type*) where
  L : I → Type
  [fin : ∀ i, Fintype (L i)]

attribute [instance] Roll.fin

def Roll.Count (R : Roll I) (U : UFrame I) (g : I → ℝ) (m : ℝ) :=
  Tendsto (fun i => Fintype.card (R.L i) * g i) U.f (𝓝 m)

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
