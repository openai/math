module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Pie.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint

/-!
# Engine job: controlling a tape meter, quoting and pricing

An insertion job uses one or two lanes and gears for the two insertion scores.
A no-insertion job (`run` false) collects only normal comparison losses.
Gear, lever and tangential temperature T are given even then; we use them
to set a buffer on both sides of the normal price range.

The wage is per unit width before helper loads. `K` is a fixed constant
while `B` is an allowed polynomial. The quoted losses may depend on the bid
multiplier; **no scaling consistency** is required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open MeterTree Pie Rates Digit FieldSetup Real

/-- Total load charged per starter, per lane. -/
def load (b : ℕ) (q : ℝ) (pair run : Bool) : ℝ :=
  if run then 1 + Fintype.card (Lane pair) * (2*b:ℝ) / (q - (2*b+1)) else 1

def zoom (p : Nat.Primes) (D : ℕ) : ℝ := (p.val:ℝ)^D

structure Control (b : ℕ) (pair : Bool) (ι : Type) where
  T : ℝ
  G : ℝ
  lever : Lever
  gear : Lane pair → Gear b
  shear : ℚ
  hues : Hues pair ι
  Cell : Type
  [fin : Fintype Cell]
  slab : Cell → Slab
  rank : Cell → ℕ
  goal : Cell → Lane pair → Tape b ℕ

attribute [instance] Control.fin

namespace Control

variable {b : ℕ} {pair : Bool} {ι : Type} (v : Control b pair ι)

abbrev Reads := v.Cell → Lane pair → Tape b ℕ
abbrev Records := v.Cell → Receipt b pair

def reads (r : v.Records) : v.Reads := fun i => (r i).read

def Exact (run : Bool) (r : v.Records) : Prop :=
  run = true → v.reads r = v.goal

/-- Gear score. -/
def index (q : ℝ) (x : v.Reads) : ℝ :=
  ∑ i, (v.slab i).length * ∑ l, (v.gear l).score v.lever q (x i l)

/-- Initial trial. Includes lever rise. -/
def initial (x : v.Reads) : ℝ :=
  v.lever.rise 0 * ∑ i, (v.slab i).length * ∑ l, (v.gear l).trial (x i l) 0

def insertion (r : v.Records) : ℝ :=
  ∑ i, (v.slab i).mass * ∑ l, (r i).price l

def loss (r : v.Records) : ℝ :=
  ∑ i, (v.slab i).mass * (r i).normalLoss

def wage (q : ℝ) (run : Bool) (t : ℝ) (r : v.Records) : ℝ :=
  load b q pair run * v.loss r +
    if run then v.insertion r + t * v.T * (v.index q v.goal - v.index q (v.reads r))
    else 0

def margin (q t : ℝ) : ℝ :=
  buffer b q (v.lever.rise 0) * (t*v.T)

variable [Fintype ι] [DecidableEq ι]

structure Plausible (p : Nat.Primes) (K B s u : ℝ) (run : Bool) : Prop where
  pos : u/B ≤ v.T
  top : v.T ≤ u*B
  range : 0 ≤ v.G ∧ v.G ≤ u*B
  unary (h : pair = false) : v.G = 0 ∧ ∀ i, v.rank i = 0
  shear :
    ∃ k : ℤ, v.shear = (p.val:ℚ)^k ∧ |(k:ℝ)| ≤ K
  faint : Hues.Faint (pot s 0.005) v.hues
  rise : v.lever.rise 0 ≤ K
  cover : Slab.Cover p v.slab
  stop (i) : exp (v.slab i).stop ≤ K
  goal (h : run = true) (i l w j) : v.goal i l w j ≤ K

variable {p : Nat.Primes}

def Safe (R s u : ℝ) (X : Lane pair → Traj p ι) : Prop :=
  Envelope R (depth s u) (pot s 0.040) v.hues X

def Scenes (D L : ℕ) (R : ℝ) (X : Lane pair → Traj p ι) (t : ℝ)
    (r : v.Records) : Prop :=
  let d := v.margin (zoom p D) t
  ∀ i, Window D L v.shear (v.rank i) X (r i) (t*v.G+d) d R (v.slab i)

/-- Through `R` recuts; insertion depth `⌊R⌋₊` or zero. -/
structure Quote (D : ℕ) (K R : ℝ) (run : Bool) (X : Lane pair → Traj p ι)
    (t : ℝ) (r : v.Records) : Prop where
  scenes : v.Scenes D (if run then ⌊R⌋₊ else 0) R X t r
  audit (i) : Audit (zoom p D) K run (t*v.T) (t*v.G) (v.slab i) (r i)

/-- Early insertion test (for an inserting unary job). Only losses
on the first level are used; only its gear trial is compared. -/

structure Tip (D : ℕ) (K s : ℝ) (X : Lane pair → Traj p ι)
    (r : v.Records) : Prop where
  scenes : v.Scenes D 1 1 X (cap s ^ 2) r
  normal (i) : (r i).normalLoss = 0
  loss (i l w j) :
    0 ≤ (r i).loss l w j ∧ exp (v.slab i).stop * (r i).loss l w j ≤ (cap s ^ 2 * v.T) / 10
  edge : 1 / K ≤ v.initial v.goal - v.initial (v.reads r)

end Control

lemma lane_unary {pair} (h : pair = false) (l : Lane pair) : l = left _ := by
  subst h
  rcases l with ⟨_ | _, h⟩
  · rfl
  · exact ((by decide : ¬ true ≤ false) h).elim

lemma card_lane (pair) : Fintype.card (Lane pair) = if pair then 2 else 1 := by
  cases pair <;> decide

lemma sum_unary {pair} {A : Type*} [AddCommMonoid A]
    (h : pair = false) (f : Lane pair → A) : ∑ l, f l = f (left _) :=
  Fintype.sum_eq_single _ (fun l n => (n (lane_unary h l)).elim)

lemma sum_binary {pair} {A : Type*} [AddCommMonoid A]
    (h : pair = true) (f : Lane pair → A) : ∑ l, f l = f (left _) + f (right h) := by
  subst h
  have : Finset.univ = {left true, right rfl} := by decide
  rw [this, Finset.sum_pair (by decide)]

end OAI.NumberTheory.Langlands.LatticeModifications.Engine
