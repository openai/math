module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Pairing
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentTracks

/-!
# Coordinate tests

Templates: a countable criterion at just the rational widths.
Use L a prime different from residue characteristic.
Pairing hypotheses for the warm/cold comparison.
Use the signed coordinate test moving just the top temperature.

Split into:

* limiting statements on the actual metric spaces;
* equivalent asymptotic of finite-test discrepancies,
  used later for transfer and selection.

These finite tests use canonical tiles. For limiting comparisons to
the literal templates they can also be read by replacing the tracks —
the claim is about the limits, not that all finite tests at all
choices of taps agree exactly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Trial

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation ThermalPrice ShiftedLattice Screen Filter Topology
open Tensor.Flat
open GHZ (Tile)

variable {ι : Type}

abbrev Rate := {q : ℚ // 0 < q}

def count (r : Rate) (step : ℝ) : ℕ :=
  ⌊(r.val : ℝ) * (step ^ 2)⁻¹⌋₊

variable (L : ℕ) [Fact L.Prime]

abbrev Labels (r : Rate) (step : ℝ) : Type :=
  Fin (count r step) → ZMod L

abbrev reg (m : ValuedScale ι) (r : Rate) : Safe m :=
  .mkOf m (fun i => Labels L r (m.step i))

def rate (r : Rate) : ℝ :=
  (r.val : ℝ) * Real.log L

lemma card_labels (r : Rate) (step : ℝ) :
    Fintype.card (Labels L r step) = L ^ count r step := by
  unfold Labels
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

-- As in Conjecture.Template.Width.Rate, FlagTests.Block.
lemma hasRate (m : ValuedScale ι) (r : Rate) :
    (reg L m r).HasRate (rate L r) := by
  apply Safe.hasRate_pow (fun _ => card_labels ..)
  have t : Tendsto (fun i => (m.step i ^ 2)⁻¹) m.U atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using m.step_zero.pow 2, .of_forall fun i => pow_pos (m.step_pos i) _⟩)
  have rq : 0 < (r.val : ℝ) := by exact_mod_cast r.property
  simpa [Function.comp_def, count, mul_comm] using (tendsto_nat_floor_mul_div_atTop rq.le).comp t

lemma warm {m : ValuedScale ι} (h : m.fire.Allows L) (r : Rate) :
    (reg L m r).Warm :=
  (hasRate L m r).warm_pow h (fun _ => ⟨_,card_labels ..⟩)

abbrev op (r : Rate) (step : ℝ) : AddCommGroup (Labels L r step) :=
  inferInstance

abbrev tile (r : Rate) (step b t : ℝ) : Tile (Labels L r step) :=
  pane (op L r step) (b * step) (t * step)

abbrev test (m : ValuedScale ι) (r : Rate) (b t : ℝ) : Track (reg L m r) :=
  Track.signedAt _ (fun i => op L r (m.step i)) b t

abbrev Code := Rate × ℚ × ℚ × ℚ × ℚ

def discrepancy (v : Profile) (step : ℝ) (o : Wheel) (c : Code) : ℝ :=
  let x := tile L c.1 step c.2.1 c.2.2.1
  let y := tile L c.1 step c.2.1 c.2.2.2.1
  let a := x.box y 0
  let s : ℝ := c.2.2.2.2
  a.ice x y s v o.side - bid x y a s o

def Pass (C : PriceSystem ι) (v : Profile) : Prop :=
  ∀ c, Tendsto (fun i => discrepancy L v (C.step i) (C.wheel i) c) C.U (𝓝 0)

variable [OperatorBounds]

def Metric (C : PriceSystem ι) : Prop :=
  ∀ (r : Rate) (b u t : ℚ),
    dist ((live C).view (test L _ r b u)) ((live C).view (test L _ r b t)) ^ 2 =
      rate L r / 2 * ((u : ℝ) - t) ^ 2

def Costs (C : PriceSystem ι) (n : ColdModel C.mood) : Prop :=
  ∀ (r : Rate) (b u t s : ℚ),
    let x := test L C.mood r b u
    let y := test L C.mood r b t
    call (n.screen.view x) (n.screen.view y) s = call ((live C).view x) ((live C).view y) s

structure CoordinateTestBounds (C : PriceSystem ι) (n : ColdModel C.mood) (v : Profile) : Prop where
  frame (r : Rate) (b t : ℝ) :
    n.screen.InFrame (test L _ r b t) ∧ (live C).InFrame (test L _ r b t)
  metric : Metric L C ↔ FlagTemplateLaws C
  costs : Costs L C n ↔ FlagTemplateLaws C
  pass : Pass L C v ↔ FlagTemplateLaws C

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Trial

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

structure CoordinateTestLaws : Prop where
  kiln : OperatorBounds
  coordinateTestBounds [OperatorBounds] (L : ℕ) [Fact L.Prime] {ι : Type} {C : PriceSystem ι} (ha : C.fire.Allows L)
    {n v} (h : Pairing C n v) :
    Trial.CoordinateTestBounds L C n v
  axis {ι : Type} {m : ValuedScale ι} (X : Safe m) (g : ∀ i, AddCommGroup (X i)) :
    ∃ d : Deck X X 1, ∀ b t : Drop m,
      ∃ (p : Course m 1) (x : d.Pick p),
        p.lim = (fun _ => b.lim, fun _ => t.lim) ∧ x.track = pennant X g b t
  bank [OperatorBounds] (L : ℕ) [Fact L.Prime] {ι : Type} {m : ValuedScale ι} (ha : m.fire.Allows L)
    {n : ColdModel m} {v} (h : n.RealizesProfile v)
    {p v'} (k : Pairing n.C p v') :
    FlagTemplateLaws n.C

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
