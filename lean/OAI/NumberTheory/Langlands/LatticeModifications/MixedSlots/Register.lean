module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Laws
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallReservoir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.CloudReady.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Flume
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Rectangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Flexible

/-!
# Pressure for mixed slots at a Festival

This is the target predicate for force:tail with mixed slots.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall
open scoped Flume

/-- Shape-dependent level threshold (worst over orientations). -/
def Piece.floor (w : Piece l) (m : Threshold) : ℕ :=
  Finset.univ.sup fun s => m (w.shape s)

lemma Piece.le_floor (w : Piece l) (m : Threshold) (s : w.Face) :
    m (w.shape s) ≤ w.floor m :=
  Finset.le_sup (f := fun s => m (w.shape s)) (Finset.mem_univ s)

/-- Duration criterion for Register. -/
def Trial.Lengthy (a : Trial w) (τ : a.Times) :=
  ∀ b, Duration.Flexible (a.r b) (w.badges b) a.U a.W (τ b)

lemma Trial.Long.lengthy {a : Trial w} {τ : a.Times} (h : a.Long τ) : a.Lengthy τ :=
  fun b => (h b).flexible (a.valid_r b) (.of_forall a.positive)

/-- Any sufficiently large common duration schedule works
(MS clock, i.e. before dividing by M² in price time). -/
lemma Trial.lengthy_eventually (a : Trial w) :
    ∀ᶠ D₀ : a.I → ℝ in atTop,
      a.Lengthy fun b i k => D₀ i / ((a.r b).micro i k).M^2 := by
  have h (b) (k : (w.badges b)) := eventually_ge_atTop
    (fun i => ((a.r b).micro i k).peak * a.W i * ((a.r b).micro i k).M^2)
  filter_upwards [eventually_all.mpr fun b => eventually_all.mpr (h b)] with t ht
  exact Trial.Long.lengthy fun b i k hk =>
    (le_div_iff₀ (pow_pos ((a.r b).micro i k).M_pos _)).mpr (ht b ⟨k, hk⟩ i)

variable [Flume]

abbrev Stamp.book (d : Stamp w) := d.A.belt w.globe.trace

variable (w)

/-- Good calibration and availability of models and headers. -/
structure Backdrop (n : ℕ) : Prop where
  covers : Covers w guild n
  average : w.setting.Average w.globe.trace
  forge (d : Stamp w) : n ≤ d.floor → d.A.Forge
  epoch (d : Stamp w) : n ≤ d.floor → ∃ e : d.A.Epoch, e.ledger = d.book
  cloud (d : Stamp w) : n ≤ d.floor → d.A.CloudReady d.book

open ArithmeticIntersections Arith
variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R)

/-- Mixed-slot pressure claim at level threshold m:

* calibration and availability;
* at every trial and bracketing: rank & energy, constant upper bound,
  including identification of the degree.
-/
structure Register (m : Threshold) : Prop where
  backdrop : Backdrop w (w.floor m)
  pressure (a : Trial w) (t : w.Tree) (τ : a.Times) : a.Lengthy τ →
    Laws w guild (w.floor m) Stamp.book a (a.assay f t τ)

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
