module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.VaryingBenchmark
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FieldApartment
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.JointLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Admissibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.WireLaw
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.MaskConvexity
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.CoordinateTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ProbabilisticSelection

/-!
# GHZ laws if varying the benchmark through B

Even interpreting *Arithmetic estimates* B6–10 with this additional variation.
See Flurry for core notions (`VaryingPriceConvergence`, `PairingV`, `VaryingThermalComparison`).
Specifications adapt those for the original criteria.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice OAI.Analysis
open Filter Topology Tensor Flat ExactCosts Arith
open Screen
open GHZ (Bin Tile)

variable {ι : Type} {m : ValuedScale ι}

/-! ## Cold model -/

structure VaryingVolumeLaws [Hot] (b : ColdModel m) (v : ι → Tensor.Flat.Profile)
    (R : ι → Subfield ℂ) (σ : (Σ i, b.J i) → (ℂ →+* ℂ)) : Prop where
  volume {X : Safe m} (x : Track X) (hx : ∀ i, InMat (R i) (x.tile i).gen.mat) :
    vol (b.showAt σ x) =
      trim b.U (fun p => (x.tile p.1).gen.coldVolume (v p.1) (b.side p.1) 0 + (x.tile p.1).pay)
  switch {X : Safe m} (x y : Track X)
    (hx : ∀ i, InMat (R i) (x.tile i).gen.mat) (hy : ∀ i, InMat (R i) (y.tile i).gen.mat)
    (a : Booth x y) (s : Drop m) :
    vol (b.showAt σ x ⊔ shift (b.showAt σ y) (-s.lim)) =
      trim b.U (fun p => a.ice (v p.1) p.1 (b.side p.1) (s.seq p.1))
  inner (i : ι) {X : Type} [Fintype X] [Nonempty X] (p q : Tile X)
    (hp : InMat (R i) p.gen.mat) (hq : InMat (R i) q.gen.mat)
    (a : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ) :
    Tendsto (fun j =>
        FlagTests.bid (voyage (σ ⟨i,j⟩) p) (voyage (σ ⟨i,j⟩) q)
          a s (.arch (b.bell ⟨i,j⟩ (b.side i))))
      (b.inner i) (𝓝 (a.ice p q s (v i) (b.side i)))

section
open ProbabilityTheory MeasureTheory Circuit

structure VaryingWireLaw [OperatorBounds] (b : ColdModel m) (v : ι → Tensor.Flat.Profile) : Prop where
  actual {X : Safe m} {c} (hc : X.HasRate c) (a u r s : Drop m)
    (d : Booth ((a.wire X).shift r.seq) ((u.wire X).shift s.seq)) :
    Tendsto (fun p => d.quoteAt p.1 (b.C.wheel p) 0)
      b.U (𝓝 (normalBid c a.lim u.lim r.lim s.lim))
  scored {X : Safe m} {c} (hc : X.HasRate c) (a u r s : Drop m)
    (d : Booth ((a.wire X).shift r.seq) ((u.wire X).shift s.seq)) :
    Tendsto (fun i => d.ice (v i) i (b.side i) 0)
      m.U (𝓝 (normalBid c a.lim u.lim r.lim s.lim))
  normal {c} (hc : 0 ≤ c) (a u r s : ℝ) :
    Integrable (fun x => max (r + a*x) (s + u*x)) (gaussianReal 0 c.toNNReal) ∧
    normalBid c a u r s = r + normalCall (c * (a-u)^2) (r-s) ∧
    normalCall (c * (a-u)^2) (r-s) =
      ∫ x : ℝ, max ((u-a)*x - (r-s)) 0 ∂gaussianReal 0 c.toNNReal

  sharp {X : Safe m} {c} (hc : X.HasRate c) (a : Drop m) : b.screen.Sharp (a.wire X)
  displacement {X : Safe m} {c} (hc : X.HasRate c) (a u : Drop m) :
    let x := b.screen.cell (a.wire X)
    let y := b.screen.cell (u.wire X)
    let variance := c * (a.lim - u.lim)^2
    vol x = 0 ∧ call x y = normalCall variance ∧
      IntegrableOn (call x y) (Set.Ioi 0) ∧ dist x y ^ 2 = variance
  centered {X : Safe m} {c} (hc : X.HasRate c) (a : Drop m) :
    Balanced (hallO b.C (b.row X)) (b.screen.cell (a.wire X))
  tensor {X Y : Safe m} {c d} (hc : X.HasRate c) (hd : Y.HasRate d)
    (a : Drop m) :
    (X ◇ Y).HasRate (c+d) ∧
    b.screen.cell (a.wire X) ⊠ b.screen.cell (a.wire Y) = b.screen.cell (a.wire (X ◇ Y))
  empty (a : Drop m) :
    (unitR : Safe m).HasRate 0 ∧ b.screen.cell (a.wire unitR) = hallO ..

end

/-! ## ShiftedLattice convergence -/

structure VaryingJointLimit [OperatorBounds] (C : PriceSystem ι) (b : ColdModel C.mood)
    {Y : Safe C.mood} (x y : Track Y) {p q : Tiles Y}
    (a : BoundedTilePair p q) (s : ℝ) : Prop where
  warm (σ : ι → (ℂ →+* ℂ)) :
    Tendsto (fun i => bid (voyage (σ i) (p i)) (voyage (σ i) (q i)) (a.bin i) s (C.wheel i))
      C.U (𝓝 (call ((Screen.live C).view x) ((Screen.live C).view y) s))
  cold (σ : (Σ i, b.J i) → (ℂ →+* ℂ)) :
    Tendsto (fun i : (Σ i, b.J i) =>
        bid (voyage (σ i) (p i.1)) (voyage (σ i) (q i.1)) (a.bin i.1) s (b.C.wheel i))
      b.U (𝓝 (call (b.screen.view x) (b.screen.view y) s))
  score {v R σ} (melts : b.VaryingPriceConvergence v R σ) (hp : ∀ i, InMat (R i) (p i).gen.mat)
      (hq : ∀ i, InMat (R i) (q i).gen.mat) :
    Tendsto (fun i => (a.bin i).ice (p i) (q i) s (v i) (b.side i))
      C.U (𝓝 (call (b.screen.view x) (b.screen.view y) s))

/-! ## Criteria -/

namespace Trial
variable (L : ℕ) [Fact L.Prime]

def VaryingTestConvergence (C : PriceSystem ι) (v : ι → Profile) : Prop :=
  ∀ c, Tendsto (fun i => discrepancy L (v i) (C.step i) (C.wheel i) c) C.U (𝓝 0)

variable [OperatorBounds]

structure VaryingTestBounds (C : PriceSystem ι) (n : ColdModel C.mood) (v : ι → Profile) : Prop where
  frame (r : Rate) (b t : ℝ) :
    n.screen.InFrame (test L _ r b t) ∧ (live C).InFrame (test L _ r b t)
  metric : Metric L C ↔ FlagTemplateLaws C
  costs : Costs L C n ↔ FlagTemplateLaws C
  pass : VaryingTestConvergence L C v ↔ FlagTemplateLaws C

end Trial

/-! ## Matching to varying roofs -/

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S : Set RPlace}

abbrev profiles (D : ι → Roof K S) : ι → Profile :=
  fun i => (D i).bench.z

def VaryingPriceBound (D : ι → Roof K S) (v : RPlace) (C : PriceSystem ι) : Prop :=
  ∀ᶠ i in C.U, ∃ Q : Warm v (C.t i), Cool (D i) Q ∧ Matches C.fire (C.price i) Q

section
open SectorLimits (EvaluationWindow)

/-- A choice of inner scopes. -/
structure VaryingSectorChoice (m : ValuedScale ι) (D : ι → Roof K S) (e : ι → EvaluationWindow K) where
  pick (i) : SectorLimits.Scope (D i) (e i)
  le (i j) : ((pick i).spark j).val ≤ m.step i

namespace VaryingSectorChoice
variable {D : ι → Roof K S} {e : ι → EvaluationWindow K}
  (c : VaryingSectorChoice m D e)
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
      Route (D i).bench (((c.pick i).sample j).1) (σ ⟨i,j⟩)) :
    (c.bank d).VaryingPriceConvergence (profiles D) (fun i => (D i).bench.incl.fieldRange) σ
  snowy : (c.bank d).RealizesProfiles (profiles D)
  ceiling : VaryingPriceBound (fun p => D p.1) none (c.bank d).C

end VaryingSectorChoice

end

section
variable {v : RPlace} {w : ValuedScale ι}

structure VaryingSwitchControl [OperatorBounds] {X : Safe w} (x y : Track X) (a : Booth x y)
    (b : ColdModel w) (s : ℝ) (m : Mount v) (D : ι → Roof K S) (hv : v ∈ S)
    (k : ℝ) : Prop where
  scored :
    call (b.showCold x) (b.showCold y) s =
      trim b.U (fun p => a.ice (profiles D p.1) p.1 (b.side p.1) s)
  bound :
    call (b.showCold x) (b.showCold y) s ≤
      trim b.U (fun p => a.mean b s m (D p.1) hv p.1 +
        9*k*Real.sqrt (w.step p.1 ^ 2 * Real.log (X.dim p.1)))
  real {c} (hc : X.HasRate c) :
    b.screen.Sharp x ∧ b.screen.Sharp y ∧
    ∃ F M : ℝ,
      Tendsto (fun i => a.ice (profiles D i) i (b.side i) s) w.U (𝓝 F) ∧
      Tendsto (fun i => a.mean b s m (D i) hv i) w.U (𝓝 M) ∧
      F = call (b.screen.cell x) (b.screen.cell y) s ∧
      F ≤ M + 9*k*Real.sqrt c

end

/-! ## High-probability template test -/

open scoped EmbeddingLaw

-- Like Lease: works uniformly in the benchmark.
structure LocalPriceSelection [OperatorBounds] (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (S : Set RPlace) (v : RPlace) (hv : v ∈ S) where
  good (D : Roof K S) (step t : ℝ) : Set (Warm v t)
  cool {D} {step t : ℝ} {Q : Warm v t} : Q ∈ good D step t → Cool D Q
  measurable (D) (step t : ℝ) : MeasurableSet (good D step t)
  mass {ι : Type} (D : ι → Roof K S) (l : Filter ι) (step t : ι → ℝ)
    (hs : ∀ i, 0 < step i) (ht : ∀ i, 0 < t i)
    (hz : Tendsto step l (𝓝 0)) (hb : ∃ c, ∀ᶠ i in l, t i ≤ c * step i) :
    Tendsto (fun i => ((D i).sheet _ (ht i)).joint v hv
      (Prod.snd ⁻¹' good (D i) (step i) (t i))) l (𝓝 1)
  flagTemplateLaws {ι : Type} (D : ι → Roof K S) (C : PriceSystem ι) (ha : C.fire.Armed)
    (hg : ∀ᶠ i in C.U, ∃ Q ∈ good (D i) (C.step i) (C.t i), Matches C.fire (C.price i) Q) :
    FlagTemplateLaws C

structure VaryingPriceConcentration [OperatorBounds] {S} (D : ι → Roof K S) {v} (hv : v ∈ S)
    (b : ChargeScale ι) : Prop where
  holds (m : Mount v) (d : ι → Side) (A : ∀ i, Set (EmbeddedPrice K v (b.t i)))
    (imp : ∀ z : ∀ i, EmbeddedPrice K v (b.t i),
      (∀ i, Supported (D i) hv (b.t_pos i) (z i)) →
      FlagTemplateLaws (m.oven b (fun i => (z i).2) d) →
      ∀ᶠ i in b.U, z i ∈ A i) :
    Likely b.U (fun i => ((D i).sheet _ (b.t_pos i)).joint v hv) A

/-! ## Combined statement -/

open SectorLimits (EvaluationWindow)
open Circuit

/-- Benchmark variation through B. -/
structure VaryingTemplateLaws : Prop where
  kiln : OperatorBounds
  -- Inner convergence marker for actual models:
  rational_melts {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {z R σ} (h : b.VaryingPriceConvergence z R σ) :
    b.VaryingPriceConvergence z (fun _ => ⊥) (fun _ => .id _)
  casting {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S}
    {ι : Type} (m : ValuedScale ι) (D : ι → Roof K S) (e : ι → EvaluationWindow K) :
    Nonempty (VaryingSectorChoice m D e) ∧ ∀ (c : VaryingSectorChoice m D e) d, c.Frozen d
  rational {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : Type} {S} {D : ι → Roof K S} {v} {C : PriceSystem ι} (h : VaryingPriceBound D v C) :
    ∀ᶠ i in C.U, Skirt (profiles D i) ⊥ (.id _) (C.wheel i)
  -- B7–9:
  switch [Hot] {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {z R σ} (h : b.VaryingPriceConvergence z R σ) :
    VaryingVolumeLaws b z R σ
  drift [OperatorBounds] {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {z} (h : b.RealizesProfiles z) :
    VaryingWireLaw b z
  veil [Hot] {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {z} (h : b.RealizesProfiles z) :
    b.Scene
  shadow [Hot] {ι : Type} {C : PriceSystem ι} (P : VaryingThermalComparison C)
    {X : Safe C.mood} (x y : P.Sail X) :
    VaryingThermalComparison.Shadow x y
  weighs [OperatorBounds] {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : Type} {S} (D : ι → Roof K S) (v : RPlace) (hv : v ∈ S)
    {w : ValuedScale ι} {b : ColdModel w} (h : b.RealizesProfiles (profiles D))
    {k : ℝ} (hk : ∀ᶠ i in w.U, w.t i ≤ k*w.step i)
    {X : Safe w} {x y : Track X} (matchup : Matched x y)
    (a : Booth x y) (s : ℝ) (m : Mount v) : VaryingSwitchControl x y a b s m D hv k
  laced [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (h : PairingV C b v) : Laced C
  cold [OperatorBounds] {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {v}
    (h : b.RealizesProfiles v) : ApartmentIsometries b.screen
  paired [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (h : PairingV C b v) :
    Passage C b
  legend_cold [OperatorBounds] {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {v}
    (h : b.RealizesProfiles v) : FieldFlagsAgree b.screen
  legend_paired [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (h : PairingV C b v) :
    FieldFlagsAgree (Screen.live C)
  points [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (h : PairingV C b v)
    (l : FlagTemplateLaws C) {n : ℕ} {X Y : Safe C.mood} (hX : X.Warm)
    {d : Deck X Y n} {p} (x : d.Pick p) :
    (Screen.live C).cell x.track =
      run (AdmissibleGate.perm x.axis) (axisProduct C X (flags C X d.g (p.pos x.plan)))
  -- B10:
  gleams [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (bg : PairingV C b v) (lace : Laced b.C)
      {Y : Safe C.mood} {x y : Track Y} {p q} (hx : RealizesTiles x p) (hy : RealizesTiles y q) :
    Nonempty (BoundedTilePair p q) ∧ ∀ (a : BoundedTilePair p q) (s : ℝ), VaryingJointLimit C b x y a s
  coordinateTestBounds [OperatorBounds] (L : ℕ) [Fact L.Prime] {ι : Type} {C : PriceSystem ι} (ha : C.fire.Allows L)
    {n v} (h : PairingV C n v) :
    Trial.VaryingTestBounds L C n v
  bank [OperatorBounds] (L : ℕ) [Fact L.Prime] {ι : Type} {m : ValuedScale ι} (ha : m.fire.Allows L)
    {n : ColdModel m} {v} (h : n.RealizesProfiles v)
    {p v'} (k : PairingV n.C p v') :
    FlagTemplateLaws n.C
  wind [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} {L : ℕ} : PairingV C b v → FlagTemplateLaws C →
    C.fire.Allows L → 1 < L → Wind C
  admissibleTracks [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} {L : ℕ} : PairingV C b v →
    C.fire.Allows L → 1 < L →
    ∀ {X : Safe C.mood}, X.Warm → 0 < X.rate → AdmissibleTracks C X
  select [OperatorBounds] (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (S : Set RPlace) (v : RPlace) (hv : v ∈ S) :
    Nonempty (LocalPriceSelection K S v hv)
  bulletin [OperatorBounds] {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : Type} {S} (D : ι → Roof K S) {v} (hv : v ∈ S) (b : ChargeScale ι) :
    VaryingPriceConcentration D hv b

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
