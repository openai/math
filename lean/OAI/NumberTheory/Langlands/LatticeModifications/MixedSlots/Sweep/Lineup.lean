module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Sensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Swept

/-!
# A crew: jobs and tours

Internal seam for `Sensors`. The potential supply `Potable` will
play the role of `SweepLaw` through block tours for force:tail (mixed slots).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Gale

variable {a : Trial w}

/-- Block tours witnessed at one epoch. -/
structure Lineup (a : Trial w) (i : a.I) where
  Index (b : w.B) : Type
  [fin : ∀ b, Fintype (Index b)]
  jobs (b : w.B) : Index b → LeafJob ((w.key b).setup S).chassis
  tour (b) : Tour ((a.r b).v i) (w.badges b).slots (jobs b)

attribute [instance] Lineup.fin

namespace Lineup
variable {i : a.I} (L : Lineup a i)

abbrev routes (y : a.Pose i) (b : w.B) := (L.tour b).routes (y b)

abbrev Decks := ∀ b, Rates.Deck (L.jobs b) p
abbrev Seats (D : L.Decks) := ∀ b, (D b).Seat

/-- Our seat validity uses a pose as token, trying the pose's routes in
all blocks at once. -/
def Fits (D : L.Decks) (H : ℝ) (C : w.B → ℝ) (s : L.Seats D) (y : a.Pose i) :=
  ∀ b, (D b).Fits H (C b) (s b) (L.routes y b)

def Good (D : L.Decks) (H : ℝ) (C : w.B → ℝ) (s : L.Seats D) :=
  ∃ y, L.Fits D H C s y

def corr (D : L.Decks) (s : L.Seats D) := ∑ b, (D b).correction (s b)
def Same (D : L.Decks) (s t : L.Seats D) := ∀ b, (D b).Same (s b) (t b)
def Tiny (D : L.Decks) (H t : ℝ) (s u : L.Seats D) := ∀ b, (D b).Tiny H t (s b) (u b)
def Affine (D : L.Decks) (s : ℝ → L.Seats D) := ∀ b, (D b).Affine (s · b)
def Motion (D : L.Decks) (q : Study (K p)) (U) (s : K p → L.Seats D) :=
  ∀ b, (D b).Motion q U (s · b)

/-- Potential test certificate. -/
structure Cert (D : L.Decks) (H : ℝ) (C : w.B → ℝ) (δ : ℝ)
    (rain : a.Pose i → ℝ) (v : L.Seats D → ℝ) : Prop where
  hit {s y} : L.Fits D H C s y → |v s + L.corr D s - rain y| ≤ δ * H
  same {s t} : L.Good D H C s → L.Good D H C t → L.Same D s t → v s = v t
  tiny {t s u} : L.Good D H C s → L.Good D H C u → t ∈ Set.Icc 0 1 → L.Tiny D H t s u →
    |v s + L.corr D s - (v u + L.corr D u)| ≤ δ * H * t
  affine {s y t} : L.Affine D s →
    (∀ r ∈ Set.Icc (-1) 2, L.Fits D H C (s r) y) → t ∈ Set.Icc 0 1 →
    |v (s 0) + L.corr D (s 0) - (v (s t) + L.corr D (s t))| ≤ δ * H * t
  motion {q : Study (K p)} : q.Admissible →
    ∀ {U}, IsOpen U → U ⊆ q.region → ∀ s, L.Motion D q U s →
      (∀ t, BLine.pt t ∈ U → L.Good D H C (s t)) →
        BLine.WPSHOn U (fun t => -v (s t))

structure Pot (H : ℝ) (C : w.B → ℝ) (δ : ℝ)
    (rain : a.Pose i → ℝ) : Prop where
  range (y) : rain y ∈ Set.Icc 0 H
  certified (D : L.Decks) : ∃ v, L.Cert D H C δ rain v

/-- Single-block sweep certificate (also lets us use unary engine move lemmas). -/
def Single (H : ℝ) (C : w.B → ℝ) (δ α : ℝ) :=
  ∀ b, ∃ scanFn, Rates.Sweeps (L.jobs b) p H α (C b) δ scanFn

end Lineup

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

open _root_.Topology

/-- Block presentations along trial, fast and with limiting votes,
including the product equations for each block. -/
structure Manifest (x : Audition a f) where
  crew (i : a.I) : Lineup a i
  fast (b) : Rates.FastJobs a.U (fun i => (crew i).jobs b)
  bounds (b N) : ∃ B, ∀ᶠ i in a.U.f, ((crew i).tour b).InBounds B (allowed a i N b)
  votes (b) : Tendsto (fun i => ((crew i).tour b).votes) a.U.f (𝓝 (weight a b))
  mass (i b) : ∏ j, ((crew i).jobs b j).mass = (x.block b).mass i
  lab (i b) : ∃ P : Lab.Parts (a.partLab R i b) (fun j => ((crew i).jobs b j).lab R),
    ∀ y, Rates.strum (x.vox i) _ P ((crew i).routes y b) = a.partCut (x.vox i) i y b

/-- Potential certificates at large epochs. -/
def Potable (x : Audition a f) :=
  ∃ m : Manifest x, ∀ H, 0 < H → ∀ C : w.B → ℝ, (∀ b, 0 ≤ C b) →
  ∀ δ > 0, ∀ α ∈ Set.Ioc 0 (1/4),
  ∀ᶠ i in a.U.f,
    (m.crew i).Single H C δ α ∧ ∀ T,
    (m.crew i).Pot H C δ (x.capsule.scan i (a.W i) H α T)

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep
