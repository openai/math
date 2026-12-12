module

public import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Completeness
public import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Restriction
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Sequence
public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalRegister

/-!
# Comparing return projections

On pairs of normal states, the return defines a nonexpansive projection. Restriction to
the high bits compares this projection with the projection on the restricted states.
-/

@[expose] public noncomputable section

open OAI.Analysis OAI.Analysis.DirectedMetric

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Return Register Growth.LimitState

variable {ι α : Type} [StateSpace.Facts] [Finite α]
variable {M : DigitScale ι} {s : RotationTree ι GaussianGL → Prop} {n : ι → ℕ}

section packet
variable {B : ScaledFamily ι} {a : Register B n α}

def packet (u : NormalState a × NormalState a) := pair u.1.node u.2.node

lemma packet_here (u : NormalState a × NormalState a) : Here (pair a a) (packet u) :=
  u.1.here.pair u.2.here

lemma packet_pairDefect (u v : NormalState a × NormalState a) :
    algebraMap ℝ _ ((NormalState.orderedDistance a).pairDefect u v) = D (packet u) (packet v) := by
  rw [packet,packet,OrderedDistance.pairDefect,map_add,NormalState.orderedDistance_D_real,NormalState.orderedDistance_D_real,D_pair]

lemma packet_le {u v : NormalState a × NormalState a} : packet u ≤ packet v ↔ u ≤ v := pair_le_pair

lemma packet_inj : Function.Injective (packet (a := a)) := fun _ _ eq =>
  le_antisymm (packet_le.mp eq.le) (packet_le.mp eq.ge)

end packet

/-- A projection base which splits over two copies of the normal state space. -/
structure ProjectionBase (s : RotationTree ι GaussianGL → Prop) (a : Register M.toScaledFamily n α) where
  base : Register M.toScaledFamily n (α⊕α)
  seat : Seat s base
  split : ∃ x y : Register M.toScaledFamily n α, pair x y = base
  normal : Normal base (pair a a)
  charged : Charged s

namespace ProjectionBase

def hot (hs : Charged s) :
    ProjectionBase s (anchor M.toScaledFamily _ 1 : Register _ n α) where
  base := anchor _ _ 1
  seat := seat_hot _
  split := ⟨_,_,pair_anchor _⟩
  normal := by rw [pair_anchor]
  charged := hs

variable {a : Register M.toScaledFamily n α} (b : ProjectionBase s a)

lemma here (u : NormalState a × NormalState a) : Here b.base (packet u) :=
  ⟨(packet_here u).band,b.normal.trans (packet_here u).normal⟩

def fitted (u : NormalState a × NormalState a) :=
  fit s b.base u.1.node u.2.node

variable [Return.Facts]

lemma pair_fitted (u : NormalState a × NormalState a) :
    pair (b.fitted u).1 (b.fitted u).2 = press s b.base (packet u) :=
  (projectionLaws M).pair_fit b.charged b.seat b.split (b.here u)

lemma fitted_here (u : NormalState a × NormalState a) :
    Here a (b.fitted u).1 ∧ Here a (b.fitted u).2 := by
  rw [← here_pair,pair_fitted]
  have h := (projectionLaws M).here_press b.seat (b.here u)
  exact ⟨h.band,b.normal.symm.trans h.normal⟩

def projectPair (u : NormalState a × NormalState a) : NormalState a × NormalState a :=
  (⟨_,(b.fitted_here u).1⟩,⟨_,(b.fitted_here u).2⟩)

lemma packet_projectPair (u : NormalState a × NormalState a) :
    packet (b.projectPair u) = press s b.base (packet u) :=
  b.pair_fitted u

def projection : PairProjection (NormalState.orderedDistance a) where
  run := b.projectPair
  idem u := by
    apply packet_inj
    rw [packet_projectPair,packet_projectPair]
    exact press_idem M b.seat (b.here u)
  nonexp u v := by
    rw [← (algebraMap_strictMono (RealGerm M.U)).le_iff_le, packet_pairDefect, packet_pairDefect,
      packet_projectPair, packet_projectPair]
    exact (projectionLaws M).D_press b.seat (b.here u) (b.here v)

lemma packet_run (u : NormalState a × NormalState a) :
    packet (b.projection.run u) = press s b.base (packet u) :=
  b.pair_fitted u

lemma fixed_iff {u : NormalState a × NormalState a} :
    b.projection.run u = u ↔ MetricFixed s (packet u) := by
  rw [← packet_inj.eq_iff,packet_run]
  exact press_eq_iff M b.seat (b.here u)

end ProjectionBase

abbrev HighState (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] :=
  NormalState (anchor M.toScaledFamily _ 1 : Register _ n α)

abbrev MarkerState (M : DigitScale ι) (α : Type) [Finite α] :=
  NormalState (FullRegister.marker M α)

namespace BitSplit

variable (C : BitSplit M) [DigitScale.Facts]

def κ (x : MarkerState M α) : HighState M C.high α :=
  ⟨highBits C.high x.node, x.band.highBits C.high_le,
    C.high_marker_normal.trans (x.normal.highBits C.high_le)⟩

lemma packet_κ (u : MarkerState M α × MarkerState M α) :
    packet (Prod.map C.κ C.κ u) = highBits C.high (packet u) :=
  (highBits_pair C.high_le ..).symm

lemma D_κ (x y : MarkerState M α) :
    (NormalState.orderedDistance _).D (C.κ x) (C.κ y) ≤ (NormalState.orderedDistance _).D x y := by
  rw [← (algebraMap_strictMono (RealGerm M.U)).le_iff_le,
    NormalState.orderedDistance_D_real, NormalState.orderedDistance_D_real]
  exact D_highBits C.high_le ..

variable {C}

def Cold.top {j : FullRegister M α} (h : C.Cold j) : MarkerState M α := ⟨j,h.here C⟩

lemma Cold.exact_κ {j : FullRegister M α} (h : C.Cold j)
    {x y : MarkerState M α} (hx : x ≤ h.top) (hy : y ≤ h.top) :
    (NormalState.orderedDistance _).D (C.κ x) (C.κ y) = (NormalState.orderedDistance _).D x y := by
  rw [← (algebraMap_strictMono (RealGerm M.U)).injective.eq_iff,
    NormalState.orderedDistance_D_real, NormalState.orderedDistance_D_real]
  exact (intervalContraction_highBits C.high_le).D_eq (h.gain C) ⟨x.band.lower,hx⟩ ⟨y.band.lower,hy⟩

lemma Cold.inf_κ {j : FullRegister M α} (h : C.Cold j)
    {x y : MarkerState M α} (hx : x ≤ h.top) (hy : y ≤ h.top) :
    C.κ (x ⊓ y) = C.κ x ⊓ C.κ y :=
  NormalState.ext ((intervalContraction_highBits C.high_le).inf (h.gain C)
    ⟨x.band.lower,hx⟩ ⟨y.band.lower,hy⟩)

variable (C)

lemma compare_κ [Return.Facts] (b : ProjectionBase s (FullRegister.marker M α)) (u : MarkerState M α × MarkerState M α) :
    Prod.map C.κ C.κ (b.projection.run u) ≤
      (ProjectionBase.hot b.charged).projection.run (Prod.map C.κ C.κ u) := by
  rw [← packet_le,packet_κ,ProjectionBase.packet_run,ProjectionBase.packet_run,packet_κ]
  refine (projectionLaws M).highBits_press C.high_le b.seat (seat_hot _) ?_ (b.here u)
  refine Normal.trans ?_ (b.normal.symm.highBits C.high_le)
  change Normal (anchor _ _ 1) _
  rw [highBits_pair C.high_le, ← pair_anchor]
  exact C.high_marker_normal.pair C.high_marker_normal

end BitSplit

open Filter Topology

lemma NormalState.sqLim {B : ScaledFamily ι} {a : Register B n α} {u : ℕ → NormalState a} {v}
    (h : Tendsto u atTop (𝓝 v)) :
    SqLim (fun i => (u i).node) v.node :=
  .of_D (fun _ => NormalState.band _) v.band (NormalState.tendsto.mp h)

/-! ## Projection at the initial pair -/

namespace Seed

variable [Microstates.Ready]
variable {L : ι → ℕ} {a b : FullRegister M Unit} (h : Seed L a b)

def bitSplit : BitSplit M where
  L := L
  short := h.short
  le_N := h.le_N

def eligible : RotationTree ι GaussianGL → Prop :=
  Eligible M h.bitSplit.high (pair a b)

include h

lemma geA : FullRegister.marker M Unit ≤ a := h.meet ▸ inf_le_right
lemma geB : FullRegister.marker M Unit ≤ b := h.meet ▸ inf_le_left

lemma fits' : EllipticReturn.Fits M.U h.eligible := h.fits

lemma fast : MetricFixed h.eligible (pair a b) := fast_seed M h.bitSplit.high _

lemma fast_high :
    MetricFixed h.eligible (pair (highBits h.bitSplit.high a) (highBits h.bitSplit.high b)) :=
  highBits_pair h.bitSplit.high_le a b ▸ fast_seed_high M h.bitSplit.high (pair a b)

lemma charged : Charged h.eligible :=
  charged_eligible h.bitSplit.high_le (imaginaryInvariant_maxwell h.maxwellA) (imaginaryInvariant_maxwell h.maxwellB)

lemma modest : Modest M h.eligible := modest_eligible M h.bitSplit.high _

variable [DigitScale.Facts]

lemma cold : h.bitSplit.Cold (b ⊔ a) :=
  ⟨h.tightB.band.sup h.tightA.band,h.geB.trans le_sup_left,h.low⟩

lemma custA : RegisterBounds a where
  tight := h.tightA
  maxwell := h.maxwellA
  liftable := h.liftableA
  here := ⟨h.tightA.band,(h.cold.here h.bitSplit).normal.middle h.geA le_sup_right⟩

lemma custB : RegisterBounds b where
  tight := h.tightB
  maxwell := h.maxwellB
  liftable := h.liftableB
  here := ⟨h.tightB.band,(h.cold.here h.bitSplit).normal.middle h.geB le_sup_left⟩

def projectionBase : ProjectionBase h.eligible (FullRegister.marker M Unit) where
  base := pair a b
  seat := ⟨(h.custA.here.pair h.custB.here).band,h.fast⟩
  split := ⟨_,_,rfl⟩
  normal := (h.custA.here.pair h.custB.here).normal.symm
  charged := h.charged

variable [Return.Facts] [Return.BoundsStable]

def comparison : ProjectionComparison h.projectionBase.projection
    (ProjectionBase.hot (M := M) (n := h.bitSplit.high) (α := Unit) h.charged).projection where
  κ := h.bitSplit.κ
  nonexp := h.bitSplit.D_κ
  compare := h.bitSplit.compare_κ h.projectionBase
  top := h.cold.top
  exact_below := h.cold.exact_κ
  inf_below := h.cold.inf_κ
  keep x := RegisterBounds x.node
  keep_inf hx hy := hx.inf hy
  stop {q m} hq hm := by
    obtain ⟨t,hq,keep,maps,closed⟩ := regBounds_stop h.charged h.modest h.fast h.custA h.custB hq hm
    refine ⟨NormalState.node ⁻¹' t,hq, fun _ hx => keep _ hx,?_,fun _ hx => maps _ hx⟩
    rw [← isSeqClosed_iff_isClosed]
    intro x y hx hy
    exact closed _ _ hx y.here (NormalState.sqLim hy)

end Seed
end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
