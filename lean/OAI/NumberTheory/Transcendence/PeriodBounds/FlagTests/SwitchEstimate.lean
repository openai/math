module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LocalPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.BalancedProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.NormalizedTiles
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ScreenPoints
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdModels
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Balanced-switch estimate

*Arithmetic estimates* Lemma B16; *p-adic Schanuel* §7.3.

See also Conjecture.Template.Bin and Conjecture.Template.Repeat.Bridge.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open NumberField ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice OAI.Analysis
open GHZ (Bin Tile)

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {S : Set RPlace} {v : RPlace}

section

variable {X : Type} [Fintype X]
variable (p q : Tile X) (a : Bin p.gen.portLayout q.gen.portLayout)
  (d : Side) (s : ℝ) (m : Mount v) {t : ℝ}

/-- One switch volume (strike subtracted from RHS).
Here we use this on rational data; the reading does not depend
on the embedding or choice of lift. -/
def ask (Q : Warm v t) : ℝ :=
  bid p q a s (m.wheel Q d)

variable (D : Roof K S) (hv : v ∈ S)

/-- Expected volume under the joint law (Places then local price).
At infinity, Places on *all* embeddings; also give single-orientation formula. -/
def mean (ht : 0 < t) : ℝ :=
  ∫ z, ask p q a d s m z.2 ∂((D.sheet t ht).joint v hv)

/-- Guarantees, finite stage. -/
structure BoundedSwitchPrice (ht : 0 < t) : Prop where
  measurable : Measurable (fun Q : Warm v t => ask p q a d s m Q)
  bounded : ∃ C, ∀ Q : Warm v t, |ask p q a d s m Q| ≤ C
  integrable {Y : Type 1} [MeasurableSpace Y] {f : Y → Warm v t}
      (hf : Measurable f) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable (fun y => ask p q a d s m (f y)) μ
  mount (Q : Warm v t) (m' : Mount v) :
    ask p q a d s m Q = ask p q a d s m' Q
  nonneg (Q : Warm v t) : 0 ≤ ask p q a d s m Q
  lower {g : ℝ} (hg : 0 < g) :
    a.ice p q s D.bench.z d - mean p q a d s m D hv ht ≤
      8*g + t^2 * Real.log (Fintype.card X) / g + 12*t +
      16 * max a.dst.rad p.rad

end

variable {ι : Type} {w : ValuedScale ι}

def Booth.mean {X : Safe w} {x y : Track X} (a : Booth x y) (b : ColdModel w)
    (s : ℝ) (m : Mount v) (D : Roof K S) (hv : v ∈ S)
    (i : ι) : ℝ :=
  FlagTests.mean (x.tile i) (y.tile i) (a.bin i) (b.side i) s m D hv (w.t_pos i)

/-- Limit conclusion; all products of matched site widths.
Rate not assumed finite except in final clause; inequality given
even at infinite rate (as a comparison of representatives in
the ordered height group).
-/
structure SwitchPriceControl [OperatorBounds] {X : Safe w} (x y : Track X) (a : Booth x y)
    (b : ColdModel w) (s : ℝ) (m : Mount v) (D : Roof K S) (hv : v ∈ S)
    (k : ℝ) : Prop where
  scored :
    call (b.showCold x) (b.showCold y) s =
      trim b.U (fun p => a.ice D.bench.z p.1 (b.side p.1) s)
  bound :
    call (b.showCold x) (b.showCold y) s ≤
      trim b.U (fun p => a.mean b s m D hv p.1 +
        9*k*Real.sqrt (w.step p.1 ^ 2 * Real.log (X.dim p.1)))
  real {c} (hc : X.HasRate c) :
    b.screen.Sharp x ∧ b.screen.Sharp y ∧
    ∃ F M : ℝ,
      Tendsto (fun i => a.ice D.bench.z i (b.side i) s) w.U (𝓝 F) ∧
      Tendsto (a.mean b s m D hv) w.U (𝓝 M) ∧
      F = call (b.screen.cell x) (b.screen.cell y) s ∧
      F ≤ M + 9*k*Real.sqrt c

structure HasSwitchBounds (D : Roof K S) (v : RPlace) (hv : v ∈ S) : Prop where
  finite {X : Type} [Fintype X] [Nonempty X]
    {p q : Tile X} (hp : Labelled p) (hq : Labelled q) (hc : colors p = colors q)
    (a : Bin p.gen.portLayout q.gen.portLayout) (d : Side) (s : ℝ) (m : Mount v)
    {t} (ht : 0 < t) : BoundedSwitchPrice p q a d s m D hv ht
  limit [OperatorBounds] {ι : Type} {w : ValuedScale ι} {b : ColdModel w} (h : b.RealizesProfile D.bench.z)
    {k : ℝ} (hk : ∀ᶠ i in w.U, w.t i ≤ k*w.step i)
    {X : Safe w} {x y : Track X} (matchup : Matched x y)
    (a : Booth x y) (s : ℝ) (m : Mount v) : SwitchPriceControl x y a b s m D hv k

structure FlagSwitchEstimates : Prop where
  kiln : OperatorBounds
  weighs {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {S : Set RPlace} (D : Roof K S) (v : RPlace) (hv : v ∈ S) : HasSwitchBounds D v hv
  orient {K : Type} [Field K] [NumberField K] {S : Set RPlace}
    (D : Roof K S) {X : Type} [Fintype X] [Nonempty X]
    {p q : Tile X} (hp : Labelled p) (hq : Labelled q)
    (a : Bin p.gen.portLayout q.gen.portLayout) (d : Side) (s : ℝ) (m : Mount none)
    {t} (ht : 0 < t)
    (emb : InfinitePlace K → (K →+* ℂ)) (he : ∀ v, InfinitePlace.mk (emb v) = v) :
    let F := D.sheet t ht
    mean p q a d s m D F.arch ht =
      ∑ v : InfinitePlace K, ((v.mult : ℝ) / Module.finrank ℚ K) *
        ∫ Q, ask p q a d s m Q ∂(F.law none F.arch (emb v))
  wire {X : Type} [Fintype X] [Nonempty X] (t : ℝ) :
    Labelled (Tile.wire X t)
  prod {X Y : Type} {p : Tile X} {q : Tile Y} :
    Labelled p → Labelled q → Labelled (p.prod q)
  rows {X Y : Type} {p : Tile X} (hp : Labelled p) (e : Y ≃ X) :
    Labelled (p.rows e)
  strength {X : Type} [Fintype X] [Nonempty X] {p : Tile X}
    (hp : Labelled p) (f : ValuationType) : Gleam f p

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
