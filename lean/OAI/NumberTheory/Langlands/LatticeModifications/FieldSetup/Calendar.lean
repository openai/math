module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.PieWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Repel
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Mimic

/-!
# Metering seasons and leases

All prices are in scale units, as in `Marks.Invoice`. Each season (after
static choices such as height policy and desired polynomial range)
has:

* scale `s`;
* polynomial bound `B` for multiplicities, tax rates, etc.,
  also for inverse margins and inverse errors;
* maximum recut `R` (logarithmic in scale);
* accuracy `ε` to use in Shines;
* scale unit limit `u0`.

Issuing a lease instantiates a rig at a stock, and freely gives fitting
plans for all small scale units. Under height bounds on the plates, and
given readings and prices as in the respective API, the plan and
swatches can back (rehearse) the claimed prices. Both claims and
readings can use the actual trajectory in the stock (or any films
that shine at those plates); it is enough to have the general MimeLaw
of Rates for this to apply.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Filter Real Rates EN Engine

structure PieSeason where
  s : ℝ
  B : ℝ
  R : ℝ
  ε : ℝ
  u0 : ℝ

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}

structure Scope.MeterSize (l : S.Scope p) (b D : ℕ) : Prop where
  perm : l.perm ^ D = 1
  large : 10 * (2*b+1:ℝ) ≤ √((p.val:ℝ)^D)

def YearlyPies (P : PieSeason → Micro → Prop) : Prop :=
  ∀ e : ℝ, 1 ≤ e →
    ∃ A ≥ (1 : ℝ), ∀ᶠ s : ℝ in atTop, ∃ ε > (0:ℝ), ∃ u0 > (0:ℝ),
      ∀ᶠ m in comap Micro.M atTop, P ⟨s,s^e,A*log s,ε,u0⟩ m

variable {m : Micro} {w : Stock m} {C : Type}

namespace Garland

abbrev Plates (G : Garland a ss ι) (l : S.Scope p) :=
  ∀ i, l.Plate a (G.side i)

variable {G : Garland a ss ι}

def Mild (X : G.Plates l) (F₀ : S.Metar) (s u : ℝ) : Prop :=
  ∀ i, (X i).Weather F₀ s u

def Lit (X : G.Plates l) (v : PieSeason) (u : ℝ)
    (tag : w.Leaf → ι) (r : Rig S.clock w C)
    (y : r.R.Film S.chassis p) : Prop :=
  ∀ j, let i := tag (r.hire.leaf j)
    (X i).Shines v.s u v.ε (G.color i) (r.hire.variant j)
      (r.R.summand j.1) (r.hire.recut j).val (y j)

end Garland

namespace PieSeason

variable [Fintype C] [DecidableEq C]

structure Layout (v : PieSeason) (r : Rig S.clock w C) : Prop where
  fits {K : LabelKit} (A : RateAtlas K) (t : Tuner) :
    (r.setup A t S.chassis v.s).Fits
  range (j) : (r.hire.recut j).val ≤ v.R

/-- A supported claim may use a trivial price on either end.
Here lo, hi, H are in physical units. -/
structure Claim (v : PieSeason) (u H lo hi : ℝ)
    (reads : Bool → ℝ → Prop) : Prop where
  low : lo ≤ 0 ∨ ∃ z, reads false z ∧ lo ≤ u * z - u/v.B
  high : H ≤ hi ∨ ∃ z, reads true z ∧ u * z + u/v.B ≤ hi

/-- A film used for pricing can test all supported claims. -/
structure Helps (v : PieSeason) (u : ℝ)
    (r : Rig S.clock w C)
    (P : r.R.Plan r.g) (F : r.R.Swatches S.chassis)
    (y : r.R.Film S.chassis p)
    (reads : Bool → ℝ → Prop) : Prop where
  reasonable : Reel.Reasonable y (body v.s)
  rehearses {K : LabelKit} {A : RateAtlas K} {G : Geo K} (t : Tuner)
      (Q : Choir A G p) {H lo hi : ℝ} :
    v.Claim u H lo hi reads →
    let setup := r.setup A t S.chassis v.s
    setup.MimeLaw Q →
    setup.Rehearses Q u H P F y lo hi

end PieSeason
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
