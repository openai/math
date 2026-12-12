module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Pattern
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Window
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.IntervalRestriction
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.MarkedBranch
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
public import Mathlib.GroupTheory.Rank

/-!
# Comparison of transverse flags: tests and outcome

For *Arithmetic estimates* §§5–7.

Scales here are sequences (as in §10) with the §4 convention of
integer k ≥ 2; a macroscopic ultrafilter is fixed on the sequence.
Use §5.1,5.2: pp tests themselves are operations on macroscopic
objects (Tier LabelOperators). Thus in particular independent of the
choice of representatives.

One expression poses one size question (`Measurement`). The
expression, including all wire instructions, is in reference
coordinates; in evaluating we first relabel each input object to
these coordinates. For the band of each slot we have an invertible
p-adic transport from reference wires to wires in the evaluation
marking. Thus its transpose on labels returns that object to the
reference coordinates.

An instance of comparison asks finitely many questions. An answer
specifies embeddings and exists_approximate_delta for measuring there, subject to some
rubric (so that, e.g., we can require these choices to actually
arise from thermal and grid data). We ask all measured sizes agree
across embeddings, and additionally we ask for standard profiles
at all chosen embeddings (on the Hodge-only states).

`Compares` packages the outcome for one spread (chart), where
transports are given by arithmetic action.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

/-- Standard interval for sizes. -/
def Therm.front : Therm := ⟨1/4, 3/4, by norm_num⟩

lemma Therm.front_lt : front.l < front.u := by norm_num [front]

namespace SchwarzBounds

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates Filter FlagInterpolation HodgeBounds MarkedSystems Matrix
open scoped Alphabet

variable [Digit] {J : Type}

/-- Abstract possible reading environment: a flag-state slot for
each index and band; and wire calculus. Slots already returned
to reference! We allocate even unused bands for ease of use. -/
structure Table (S : Scale ℕ) (n : J → Type) [∀ j, Fintype (n j)] where
  C : LabelOperators S
  read (j : J) (K : ℕ → Region) [S.Brief K] :
    C.Obj (fun i => DigitWindows.CTag (n j) (K i))

/-- Bounded generator rank. -/
def Few (S : Scale ℕ) (X : ℕ → Type)
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] : Prop :=
  ∃ d, ∀ᶠ i in S.U, AddGroup.rank (X i) ≤ d

variable {S : Scale ℕ} {n : J → Type} [∀ j, Fintype (n j)]

/-- Inputs to measurements: anchors (bounded generator rank),
or slots on finite bands. All in finite-width registers. -/
inductive ScalarFaces : (X : ℕ → Type) →
    [∀ i, Alphabet (X i)] → [∀ i, AddCommGroup (X i)] → [S.Narrow X] →
    (∀ t : Table S n, t.C.Obj X) → Prop where
| cold {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X] :
    Few S X → ScalarFaces X (fun _ => ⊥)
| hot {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X] :
    Few S X → ScalarFaces X (fun _ => ⊤)
| read (j : J) {K : ℕ → Region} [S.Brief K] {l r : ℝ} :
    S.Box K l r → ScalarFaces _ (fun t => t.read j K)

abbrev Expressible {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
    [S.Narrow X] (a : ∀ t : Table S n, t.C.Obj X) :=
  DigitWindows.PP Table.C ScalarFaces a

/-- Measurement the size of a PP expression. -/
inductive Measurement : (Table S n → ℝ) → Prop where
| size {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    {a : ∀ t : Table S n, t.C.Obj X} :
    Expressible a → Measurement (fun t => t.C.size (a t))

/-- Data to measure one pair of flags. -/
structure Score (S : Scale ℕ) (n : Type) [DecidableEq n] [Fintype n] where
  wt : n → ℤ
  F : Tape (UltraGerm S.U ℂ) n
  G : Tape (UltraGerm S.U ℂ) n
  g : ℕ → GL n ℤ_[Digit.val]

variable {m : Type} [DecidableEq m] [Fintype m]

def Score.pack (x : Score S m) : Pack S.U m :=
  .two x.wt x.F x.G

def Score.diag (x : Score S m) : Pack S.U m :=
  .one x.wt x.G

/-- Return to reference. -/
def relay (r : Region) (g : GL m ℤ_[Digit.val]) :
    DigitWindows.CTag m r ≃+ DigitWindows.CTag m r :=
  (DigitWindows.ccontraAdd (Word r)
    (GeneralLinearGroup.map (PadicInt.toZModPow r.len) g)).symm

variable [Arena.Facts]

/-- Standard profile: cold to the left, hot to the right. -/
structure Standard {Ω m : Type} [Finite m]
    {B : Batch Ω} {t : Therm} (a : ComplexBand B t m) : Prop where
  cold {K : Ω → Region} {l r : ℝ} : B.Box K l r → r ≤ 0 →
    a.onBand K = Obj.anchor _ _ t.l
  hot {K : Ω → Region} {l r : ℝ} : B.Box K l r → 0 ≤ l →
    a.onBand K = Obj.anchor _ _ t.u

/-- Apparatus for one embedding sequence. -/
structure Tint (S : Scale ℕ) (k : LogScale S.U) (N : ℕ) where
  arena : ℕ → Arena
  W : Square ⟨S, arena⟩ Therm.front
  ξ : Splits
  c : ℝ
  L : Lamp ⟨S, arena⟩ Therm.front
  lights : L.Lights k N W ξ c
  generic : Generic k N W ξ
  fervent : Batch.VanishingBatch ⟨S, arena⟩

attribute [instance] Tint.fervent

variable {k : LogScale S.U} {N : ℕ}

namespace Tint
variable (t : Tint S k N)

abbrev B : Batch ℕ := ⟨S, t.arena⟩

@[implicit_reducible] def C : LabelOperators S :=
  t.B.stratos _ _ Therm.front_lt

def obj {m : Type} [Finite m] (r : ℕ → Region) [S.Brief r] (X : Pack S.U m) :
    t.C.Obj (fun i => DigitWindows.CTag m (r i)) :=
  ⟨t.L.obj r X, t.lights.band r X⟩

def reading (x : Score S m) (r : ℕ → Region) [S.Brief r] :
    t.C.Obj (fun i => DigitWindows.CTag m (r i)) :=
  t.C.run (fun i => relay (r i) (x.g i)) (t.obj r x.pack)

@[implicit_reducible] def table [∀ j, DecidableEq (n j)]
    (x : ∀ j, Score S (n j)) : Table S n where
  C := t.C
  read j r := t.reading (x j) r

end Tint

variable {I : Type}

/-- Raw choices for comparison across packets. -/
structure Answer (S : Scale ℕ) (k : LogScale S.U) (N : ℕ) (P : ℕ → Leaf I) where
  pick (i : I) (ω : ℕ) : Pick (P ω) i
  tint (i : I) : Tint S k N

/-- Additional standards to which we'll hold the answer. -/
structure ComparisonCondition where
  approves {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {I : Type} {P : ℕ → Leaf I}
    (hi : ℝ) (A : Answer S k N P) : Prop

/-- Require η positive by a given floor (for positive floor).
In this variant the rubric checks only the floor. -/
def ComparisonCondition.floor (η : ℝ → ℝ) : ComparisonCondition where
  approves hi A := ∀ i, η hi ≤ (A.tint i).L.ηs

section
variable [∀ j, DecidableEq (n j)] {P : ℕ → Leaf I}

/-- All tests agreed. -/
structure Accord {D : Type} (R : ComparisonCondition) (lo hi : ℝ)
    (q : D → Table S n → ℝ) (A : Answer S k N P) (x : I → ∀ j, Score S (n j)) : Prop where
  common : ∃ β ∈ Set.Ioo lo hi, ∀ i, (A.tint i).ξ.s = β ∧ (A.tint i).ξ.a = β
  approved : R.approves hi A
  agree (d : D) (i i' : I) :
    q d ((A.tint i).table (x i)) =
    q d ((A.tint i').table (x i'))
  profile (i : I) (j : J) : Standard ((A.tint i).L.state (x i j).diag)

/-- Compare the states for the indicated packet scores (which can
depend on the picked embeddings). -/
def ComparablePackets (R : ComparisonCondition) (k : LogScale S.U) (N : ℕ) (lo hi : ℝ) (P : ℕ → Leaf I)
    (x : ∀ i, (∀ ω, Pick (P ω) i) → ∀ j, Score S (n j)) : Prop :=
  ∀ {D : Type} [Finite D] (q : D → Table S n → ℝ), (∀ d, Measurement (q d)) →
    ∃ A : Answer S k N P, Accord R lo hi q A (fun i => x i (A.pick i))

end

structure Window (α lo hi : ℝ) : Prop where
  pos : 0 < α
  lower : max (7/10) ((1+α)/2) < lo
  open_lt : lo < hi
  upper : hi < 1

structure ArithmeticScale (S : Scale ℕ) (k : LogScale S.U) : Prop where
  tr : S.Trace k
  nat (ω : ℕ) : ∃ n : ℕ, k.height ω = n

/-- Just the data of flags and transports, in markings. -/
structure Screen (H : Hall) (n : Type) [DecidableEq n] [Fintype n] where
  wt : n → ℤ
  F : H.Mark → Tape ℂ n
  G : H.Mark → Tape ℂ n
  ρ : H.Anchor →* GL n ℤ_[Digit.val]

variable {H : Hall}

/-- Ranges fit near the limit point. For asserting bounds independently
of comparison (e.g. for its uses as hypothesis). -/
def Screen.Fits (N : ℕ) (V : Screen H m) : Prop :=
  ∀ᶠ y in nhds H.zero, FlagInterpolation.Fits N (V.F y) ∧ FlagInterpolation.Fits N (V.G y)
-- Weight bound independently if needed.

def MarkedOrbitBranch.jump (b : MarkedOrbitBranch H I) {i : I} (p : Pick b.leaf i) : H.Anchor :=
  H.moor b.x (b.plays p) (H.via p.aut.toRingHom (b.plays_spec p))

/-- Slots at the packet return points. -/
def Screen.score (S : Scale ℕ) (V : Screen H m)
    (b : ℕ → MarkedOrbitBranch H I) {i} (p : ∀ ω, Pick (b ω).leaf i) : Score S m where
  wt := V.wt
  F := fuse S.U fun ω => V.F ((b ω).plays (p ω))
  G := fuse S.U fun ω => V.G ((b ω).plays (p ω))
  g ω := V.ρ ((b ω).jump (p ω))

variable [∀ j, DecidableEq (n j)]

def ComparesAt (R : ComparisonCondition) (V : ∀ j, Screen H (n j)) (N : ℕ) : Prop :=
  ∀ {S : Scale ℕ} {k : LogScale S.U}, ArithmeticScale S k →
    ∀ {I : Type} [Finite I] [Nonempty I] {α lo hi : ℝ} {b : ℕ → MarkedOrbitBranch H I},
    Window α lo hi → BranchHeight k (fun ω => (b ω).toBranch) α → MarkedOrbitBranch.Clusters S.U b →
      ComparablePackets R k N lo hi (fun ω => (b ω).leaf) (fun _ p j => (V j).score S b p)

/-- Comparison for all sufficiently large ranges. -/
def Compares (R : ComparisonCondition) (V : ∀ j, Screen H (n j)) : Prop :=
  ∀ᶠ N in atTop, ComparesAt R V N

def Screen.Compares (R : ComparisonCondition) (V : Screen H m) : Prop :=
  SchwarzBounds.Compares R (fun _ : Unit => V)

end SchwarzBounds
end OAI.NumberTheory.Transcendence.PeriodBounds
