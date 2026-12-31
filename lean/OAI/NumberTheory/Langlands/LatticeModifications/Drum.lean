module

public import OAI.NumberTheory.Langlands.Pile
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fast

/-!
# Drum extras (worker copies at a fixed label)

Auxiliary single-leaf coupons appended to ordinary scans.
They fit in front of any word. Used for measuring slope intersection
tests for box pressures.

Use no Drum hypotheses when there are no extra coupons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open MGL Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*}

structure Drum (S : FieldSetup F) (I : Type*) where
  slot : ℕ
  fast : Badge
  here : I → AutoSpace S.n F
  color : Bool → S.clock.Color

namespace Drum

variable (d : Drum S I)

def reindex (g : J → I) : Drum S J where
  slot := d.slot
  fast := d.fast
  here := d.here ∘ g
  color := d.color

structure Valid (r : Station I l y) (U : UFrame I) (A : Badges) : Prop where
  fast : r.Fast U A d.slot d.fast
  compact : ∃ n, ∀ᶠ i in U.f, d.here i ∈ S.levels n
  strict (b) : S.clock.Strict ((y d.slot).order b) (d.color b)
  spread (b) : S.clock.Spread (Real.log p) (d.color b)

/-- Extra at one reading side, when that slot is present. -/
abbrev Note (A : Badges) := { _b : Bool // d.slot ∈ A.slots }

abbrev Tape (A : Badges) := List (d.Note A)

variable (r : Station I l y) {A : Badges}

abbrev Good (U : UFrame I) (t : d.Tape A) :=
  t ≠ [] → d.Valid r U A

abbrev chip := r.x d.fast

abbrev micro (i : I) := r.micro i d.fast

abbrev worker (m : Micro) : m.Worker := (0, false)

abbrev leaf (i) : (d.micro r i).Leaf := some (worker (d.micro r i))

def site (i) (x : ((r.v i).quake d.slot).Pair) (b : Bool) :
    ((r.v i).quake d.slot).Site b :=
  ⟨x.string b, d.here i⟩

def song (i) (x : ((r.v i).quake d.slot).Pair) (b : Bool) :=
  (d.site r i x b).songs (d.color b) (d.micro r i) (d.leaf r i)

def note (i) (X : r.poses A i) (n : d.Note A) :=
  d.song r i (X.pair ⟨_, n.2⟩) n

def rollScale (k a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => k * rollScale k a n

def stretch (i : I) (a : ℝ) := rollScale (d.micro r i).tail a

lemma stretch_zero (i a) : d.stretch r i a 0 = a := rfl

lemma stretch_succ (i a n) :
    d.stretch r i a (n+1) = (d.micro r i).tail * d.stretch r i a n :=
  rfl

lemma stretch_eq (i a n) :
    d.stretch r i a n = (d.micro r i).tail ^ n * a := by
  induction n <;> simp [stretch_zero, stretch_succ, *, pow_succ', mul_assoc]

lemma stretch_pos (i n) {a} (ha : 0 < a) : 0 < d.stretch r i a n := by
  rw [d.stretch_eq]; positivity

variable {K : LabelKit}

abbrev stamp (R : RateAtlas K) (i) :=
  S.chassis.leafLab R (d.chip r) (d.micro r i) (d.leaf r i)

abbrev lab (R : RateAtlas K) (P : Reserve) (A : Badges) (t : d.Tape A) (i) :=
  Lab.pile (d.stamp r R i) (r.lab R P A i) t.length

variable [GenericKit.{0}] {R : RateAtlas K}

section point

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

def pin (D : Vox R p C) (i) (x : ((r.v i).quake d.slot).Pair) (b : Bool) :
    D.cuts (d.stamp r R i) :=
  D.leaf (d.chip r) (d.song r i x b) 0

def cut (D : Vox R p C) (P : Reserve) (A : Badges) (t : d.Tape A)
    (i) (X : r.poses A i) : D.cuts (d.lab r R P A t i) :=
  D.weave.heap (r.cut D P A i X)
    (fun n : d.Note A => d.pin r D i (X.pair ⟨_, n.2⟩) n) t

lemma cut_nil (D : Vox R p C) (P : Reserve) (A : Badges) (i) (X : r.poses A i) :
    d.cut r D P A [] i X = r.cut D P A i X := rfl

lemma cut_cons (D : Vox R p C) (P : Reserve) (A : Badges) (n : d.Note A)
    (t : d.Tape A) (i) (X : r.poses A i) :
    d.cut r D P A (n :: t) i X =
    D.weave.mul (d.pin r D i (X.pair ⟨_, n.2⟩) n) (d.cut r D P A t i X) := rfl

end point

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  (D : ∀ i, Vox R p (C i)) (q : Gears) (P : Reserve)

def capsule (A : Badges) (t : d.Tape A) : Capsule C (r.poses A) where
  bundle i := (D i).wire (d.lab r R P A t i)
  cut i := d.cut r (D i) P A t i
  mass i := d.stretch r i ((r.capsule D q P A).mass i) t.length
  unit i := d.stretch r i ((r.capsule D q P A).unit i) t.length
  mass_pos i := d.stretch_pos r i _ ((r.capsule D q P A).mass_pos i)
  unit_pos i := d.stretch_pos r i _ ((r.capsule D q P A).unit_pos i)

lemma capsule_nil (A : Badges) :
    d.capsule r D q P A [] = r.capsule D q P A := rfl

end Drum

end OAI.NumberTheory.Langlands.LatticeModifications
