module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PointwiseBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLaw
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchConvention
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.ModelConvergence

/-!
# Realizing the cold model

*Arithmetic estimates* B7. Also used *p-adic Schanuel* §7.3. From Scope (SectorLimits.SectorLimitLaws) to
ultrafilter cloud and deterministic calculation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open SectorLimits ExactCosts Arith
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice OAI.Analysis Filter Topology
open GHZ (Tile Bin)

variable {ι : Type} {m : ValuedScale ι}

/-- Agreement of switch volumes with join volumes in cold models.
Includes coefficient conjugation. Arbitrary exact payments on each
input and a varying strike (put any *divergent* strike directly into
one of the input payments!). -/
structure Sheets [Hot] (b : ColdModel m) (v : Tensor.Flat.Profile)
    (R : Subfield ℂ) (σ : (Σ i, b.J i) → (ℂ →+* ℂ)) : Prop where
  volume {X : Safe m} (x : Track X) (hx : ∀ i, InMat R (x.tile i).gen.mat) :
    vol (b.showAt σ x) =
      trim b.U (fun p => (x.tile p.1).gen.coldVolume v (b.side p.1) 0 + (x.tile p.1).pay)
  switch {X : Safe m} (x y : Track X)
    (hx : ∀ i, InMat R (x.tile i).gen.mat) (hy : ∀ i, InMat R (y.tile i).gen.mat)
    (a : Booth x y) (s : Drop m) :
    vol (b.showAt σ x ⊔ shift (b.showAt σ y) (-s.lim)) =
      trim b.U (fun p => a.ice v p.1 (b.side p.1) (s.seq p.1))
  inner (i : ι) {X : Type} [Fintype X] [Nonempty X] (p q : Tile X)
    (hp : InMat R p.gen.mat) (hq : InMat R q.gen.mat)
    (a : Bin p.gen.portLayout q.gen.portLayout) (d : Side) (s : ℝ) :
    Tendsto (fun j =>
        FlagTests.bid (voyage (σ ⟨i,j⟩) p) (voyage (σ ⟨i,j⟩) q)
          a s (.arch (b.bell ⟨i,j⟩ d)))
      (b.inner i) (𝓝 (a.ice p q s v d))

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S : Set RPlace}

/-- A choice of inner scopes. -/
structure SectorChoice (m : ValuedScale ι) (D : Roof K S) (e : ι → EvaluationWindow K) where
  pick (i) : Scope D (e i)
  le (i j) : ((pick i).spark j).val ≤ m.step i

namespace SectorChoice
variable {D : Roof K S} {e : ι → EvaluationWindow K}
  (c : SectorChoice m D e)
  (d : ι → Side)

@[implicit_reducible]
def bank : ColdModel m where
  J i := (c.pick i).ι
  inner i := (c.pick i).U
  side := d
  t p := ((c.pick p.1).spark p.2).val
  price p := ((c.pick p.1).sample p.2).2
  le_step _ := c.le _ _
  zero i := (c.pick i).dying

structure Frozen : Prop where
  melts σ (routes : ∀ i j,
      Route D.bench (((c.pick i).sample j).1) (σ ⟨i,j⟩)) :
    (c.bank d).Melts D.bench.z D.bench.incl.fieldRange σ
  snowy : (c.bank d).RealizesProfile D.bench.z
  ceiling : Ceiling D none (c.bank d).C

end SectorChoice

structure TrackVolumeLaws [Hot] (C : PriceSystem ι) : Prop where
  volume {X : Safe C.mood} (x : Track X) :
    vol (x.lat C) =
      trim C.ultra (fun i => (C.wheel i).vol (x.tile i).gen + (x.tile i).pay)
  switch {X : Safe C.mood} (x y : Track X) (b : Booth x y) (s : Drop C.mood) :
    vol (x.lat C ⊔ shift (y.lat C) (-s.lim)) =
      trim C.ultra (fun i => b.quoteAt i (C.wheel i) (s.seq i))
  shift {X : Safe C.mood} (x : Track X) (s : Drop C.mood) :
    (x.shift s.seq).lat C = ShiftedLattice.shift (x.lat C) s.lim

structure ColdModelExistence : Prop where
  route {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (B : ConicProfile K) (ρ) : ∃ σ, Route B ρ σ
  coldPrices : SectorLimitLaws
  casting {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S}
    {ι : Type} (m : ValuedScale ι) (D : Roof K S) (e : ι → EvaluationWindow K) :
    Nonempty (SectorChoice m D e) ∧ ∀ (c : SectorChoice m D e) d, c.Frozen d
  wire : ColdWireLaws
  switch [Hot] {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {v R σ}
    (h : b.Melts v R σ) :
    Sheets b v R σ
  quotations [Hot] {ι : Type} (C : PriceSystem ι) : TrackVolumeLaws C
  pay {X : Type} (p q : Tile X) (b : Bin p.gen.portLayout q.gen.portLayout)
    (f : ValuationType) (t s : ℝ) (x : X) (j) :
    (ticker p q b f t s).mat x j =
      cash f (b.score p q s j / t) * (b.gen p q).mat x j

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
