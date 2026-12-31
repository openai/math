module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.CategoryTheory.Langlands.WindowTensor

public import OAI.NumberTheory.Langlands.LatticeModifications.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Integrity

/-!
# Numeric arithmetic pressure program

Letter data implicit in a Station and a set of Badges.
Tier: a countable exhaustion specifying allowed poses. Intended here
for labels in a compact set, offsets in the allowed cubes, and leg
descriptor data on a chosen side in bounded sets, moored through
positive depth to finite lists.
For anchor centers see `Coset/Anchor` and `WageMoor`.

The lengths are literal: an array offers at each sampled pose a
*generic reduction* slid into the chosen window, then takes length
of the join as fraction of the normalizing unit. Only the last
number now goes into the statistic (no object operations across
evaluations). This is done *before* the microscopic limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Filter
open scoped Ac _root_.Topology

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

/-- A scalar evaluation from the fleet. -/
structure Fleet.Single (f : Fleet R p) where
  C : Ac.{0}
  [ab : Abel C]
  [td : TauDepth C]
  [me : Measured C]
  [lc : LengthComplete C]
  [core : LocalCore C]
  [sem : SemTensor C]
  [tail : TailTensor C]
  [star : StarTensor C]
  [window : WindowTensor C]
  [solo : Subsingleton (Eval C)]
  D : Vox R p C
  has : f.has D

namespace Fleet.Single
attribute [instance] ab td me lc core sem tail star window solo
end Fleet.Single

/-- Program data with viewport. -/
structure Program (f : Fleet R p) (U : UFrame I) (l : S.Scope p)
    (y : ℕ → S.QuakeShape) where
  r : Station I l y
  A : Badges
  P : Reserve
  v : Viewport U
  tier : ℕ → Set (Σ i, r.poses A i)
  tier_mono : Monotone tier

namespace Program

variable {f : Fleet R p} (pgr : Program f U l y)

abbrev poses := pgr.r.poses pgr.A
abbrev Pose := Σ i, pgr.poses i
abbrev Sample := ∀ i, Finset (pgr.poses i)
abbrev price := pgr.Pose → ℝ
abbrev mass (i : I) := pgr.P.mass pgr.A (pgr.r.micro i) * (pgr.r.s i).weight pgr.A
abbrev unit (i : I) := pgr.P.unit pgr.A (f.gears S.chassis) (pgr.r.s i)
  pgr.r.x (pgr.r.micro i)

/-- Fixed tier, fixed budget array. -/
abbrev arrays : Set pgr.Sample := rolls U pgr.mass pgr.unit pgr.tier

abbrev cap (e : I → f.Single) :=
  pgr.r.capsule (fun i => (e i).D) (f.gears S.chassis) pgr.P pgr.A

lemma mass_pos (i) : 0 < pgr.mass i := by
  unfold mass
  positivity

lemma arrays_nonempty : pgr.arrays.Nonempty :=
  ⟨_, rolls.empty⟩

lemma arrays_directed : DirectedOn (· ≤ ·) pgr.arrays := by
  classical
  exact fun _ ha _ hb => ⟨_, rolls.union pgr.tier_mono pgr.mass_pos ha hb,
    fun _ => Finset.subset_union_left, fun _ => Finset.subset_union_right⟩

/-- Window length on one array. -/
def length (h : pgr.price) (a : pgr.Sample) (i : I) (e : f.Single) : ℝ :=
  (pgr.cap (fun _ => e)).cost pgr.v h a i

lemma length_cost (h) (a) (i) (e) :
    pgr.length h a i (e i) = (pgr.cap e).cost pgr.v h a i := rfl

/-- Length per width on a constant offer (single width, window this wide). -/
def rate (a : pgr.Sample) (i : I) (d : ℝ) (e : f.Single) : ℝ :=
  (pgr.cap (fun _ => e)).rate a i d

open PressureStat

abbrev arrayCost (h) (a : pgr.arrays) := pgr.length h a

variable (m : I → Statistic f.Single)

/-- Pressure on an offer schedule. -/
def pressure (h : pgr.price) : ℝ :=
  PressureStat.pressure U (pgr.arrayCost h) m

abbrev Regular (h : pgr.price) : Prop :=
  PressureStat.Regular U (pgr.arrayCost h) m

/-- Secant and left rank bound on the pressure of shifted pair-offers.
The derivative is taken at `-u` as a function of the shift of h. -/
def RawTail (F : ℝ → ℝ) (x B : ℝ) : Prop :=
  (∀ d, 0 < d → F x - F (x-d) ≤ d * B) ∧
  ∃ r ≤ B, HasDerivWithinAt F r (Set.Iio x) x

abbrev mix (h g : pgr.price) (t : ℝ) : pgr.price :=
  fun x => max (g x) (h x + t)

def Tail (h g : pgr.price) (u B : ℝ) : Prop :=
  (∀ t, pgr.Regular m (pgr.mix h g t)) ∧
  RawTail (fun t => pgr.pressure m (pgr.mix h g t)) (-u) B

def Energy (h g : pgr.price) (B : ℝ) : Prop :=
  pgr.Regular m h ∧ pgr.Regular m g ∧ pgr.pressure m h - pgr.pressure m g ≤ B

/-- Everywhere upper slope on constant offers. -/
def Upper (w : ℝ) : Prop :=
  (∀ c, pgr.Regular m (fun _ => c)) ∧
  ∀ c, RawTail (fun t => pgr.pressure m (fun _ => t)) c w

/-- Saturation on positive constants. -/
def Saturates (w : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → pgr.Regular m (fun _ => c) ∧ pgr.pressure m (fun _ => c) = c * w

/-- Larger-windows clause. Width units as in the viewport.
Even the arrays can be chosen independently of the statistic. -/
def Grows (w : ℝ) : Prop :=
  ∀ c, 0 < c → ∀ ε > 0, ∃ a ∈ pgr.arrays, ∀ᶠ i in U.f,
    ∀ d ≥ pgr.v.width i * c, Boxed (pgr.rate a i d) ∧
      ∀ m : Statistic f.Single, w - ε ≤ m.mean (pgr.rate a i d)

end Program
end OAI.NumberTheory.Langlands.LatticeModifications
