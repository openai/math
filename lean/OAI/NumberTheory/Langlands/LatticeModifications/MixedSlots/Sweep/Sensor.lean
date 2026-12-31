module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gales

/-!
# Joint sweep result on camp sections

Project to tours in each block; joint potential supplies PSH jointly.
This interface closes off the dependency on crop and touring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Gale

abbrev weight (a : Trial w) (b : w.B) := (a.r b).votes (w.badges b) ⊤

abbrev allowed (a : Trial w) (i : a.I) (N : ℕ) (b : w.B) : Set (a.Part b i) :=
  (a.r b).AllowsMark (w.badges b) N i

abbrev Volt (w : Piece l) := ∀ b, Arrays ((w.key b).setup S) (w.badges b).slots

/-- The currency of an accent (block voltage array). -/
def charge (a : Trial w) (ξ : Volt w) : ℝ :=
  ∑ b, cost (weight a b) (ξ b)

def Allows (a : Trial w) (N : ℕ) {i : a.I} (y : a.Pose i) :=
  ∀ b, y b ∈ allowed a i N b

/-- A camp in every block, with a section over poses. -/
structure Tent (a : Trial w) (i : a.I) where
  camp (b) : Camp ((a.r b).v i) (w.badges b).slots
  lift (b) : a.Part b i → (camp b).D
  through (b y) : (camp b).pose (lift b y) = y

namespace Tent

variable {a : Trial w} {i : a.I} (t : Tent a i)

def Good (P : ℝ) (N : ℕ) :=
  ∀ b, (t.camp b).Good P N

abbrev volt (y : a.Pose i) : Volt w := fun b => (t.camp b).volt (t.lift b (y b))

def Accent (X : Sheet p) (P r : ℝ) (N : ℕ) (y : X.Pt → a.Pose i) (ξ : X.Pt → Volt w) :=
  ∀ b, (t.camp b).Accent X P r N (fun z => t.lift b (y z b)) (ξ · b)

/-- Sweep approximation on a tent, including the approximate arc test at
any synchronized accent (error proportional to accent budget). Analog of
`Gale.Forecast`; for mixed-slot force:tail we don't need to compare tents. -/
structure Sensor (P : ℝ) (N : ℕ) (η : ℝ) (rain : a.Pose i → ℝ) where
  u : a.Pose i → ℝ
  estimate {y} : Allows a N y → |u y + charge a (t.volt y) - rain y| ≤ η * P
  arc (X : Sheet p) {r} : r ∈ Set.Icc 0 P → ∀ {y ξ}, t.Accent X P r N y ξ →
    (∀ z, Allows a N (y z)) →
    X.AW (η*r) (fun z => u (y z) - charge a (ξ z))

end Tent

variable {a : Trial w} [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

/-- Existence of joint sweep potentials with estimates. -/
def Sensors (x : Audition a f) :=
  ∀ (H P : ℝ) (N : ℕ), 0 < H → H ≤ P → ∀ η > 0,
  ∀ α ∈ Set.Ioc 0 (1/4), ∀ᶠ i in a.U.f,
    ∀ T, ∀ t : Tent a i, t.Good P N →
      Nonempty (t.Sensor P N η (x.capsule.scan i (a.W i) H α T))

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep
