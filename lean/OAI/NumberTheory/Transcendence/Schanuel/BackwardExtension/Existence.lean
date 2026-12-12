module

public import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Projection
public import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Distance
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Cost
public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Vertical

/-!
# Existence of a descending sequence

The diamond identity relates positive and conjugate steps. Backward extension and
vertical propagation give a sequence preserving activity and resolution at every step.
-/

public noncomputable section

open OAI.Analysis OAI.Analysis.DirectedMetric

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

/-! ## Backward extension on the high bits

Joint projection and elliptic calibration define fixed edges. Equality of the directed
distances is needed only on these edges. -/

namespace BackwardExtension

open Growth.LimitState Register Return Filter Topology

variable {ι α : Type} [StateSpace.Facts] [Finite α]
variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {n : ι → ℕ} {s : RotationTree ι GaussianGL → Prop}

lemma AdmissiblePair.ellipticTest {x y : Register M.toScaledFamily n α} (h : AdmissiblePair s x y) :
    EllipticTest s x y :=
  .of_fast h.fast h.left.finance h.right.finance

lemma balance (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s) :
    Balance M s := by
  intro n α _ x y h
  exact h.ellipticTest.norm hc hl hf h.left.here h.right.here

lemma AdmissibleState.tendsto {x : ℕ → HighState M n α} {y}
    (hx : ∀ i, AdmissibleState (x i).node) (h : Tendsto x atTop (𝓝 y)) :
    AdmissibleState y.node :=
  ⟨y.here, finance_of_sqLim (.const _) (NormalState.sqLim h) (fun i => (hx i).finance)⟩

section
variable [Return.Facts]

lemma admissiblePair_run (hc : Charged s) {x y : HighState M n α} (hx : AdmissibleState x.node) (hy : AdmissibleState y.node) :
    let z := (ProjectionBase.hot hc).projection.run (x, y)
    AdmissiblePair s z.1.node z.2.node := by
  intro z
  have hs : AdmissibleState (pair z.1.node z.2.node) := by
    change AdmissibleState (packet z)
    rw [show z = _ from rfl, ProjectionBase.packet_run]
    exact ⟨(projectionLaws M).here_press (seat_hot _) (hx.pair hy).here,
      finance_hot_press M (hx.pair hy).here (hx.pair hy).finance⟩
  obtain ⟨h₁, h₂⟩ := admissibleState_pair.mp hs
  exact ⟨h₁, h₂, (ProjectionBase.hot hc).fixed_iff.mp ((ProjectionBase.hot hc).projection.idem _)⟩

@[expose] def fixedEdges (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s) :
    FixedEdges (ProjectionBase.hot (M := M) (n := n) (α := α) hc).projection where
  edge x := AdmissiblePair s x.1.node x.2.node
  fixed hx := (ProjectionBase.hot hc).fixed_iff.mpr hx.fast
  edge_inf hx hy := hx.inf hy
  edge_above {x y} hx le hy :=
    ⟨hx.left.above le.1 y.1.band.upper, hx.right.above le.2 y.2.band.upper,
      (ProjectionBase.hot hc).fixed_iff.mp hy⟩
  balance hx hy := by
    rw [← (algebraMap_strictMono (RealGerm M.U)).injective.eq_iff,
      NormalState.orderedDistance_D_real, NormalState.orderedDistance_D_real]
    exact Balance.match_D (balance hc hl hf) hx hy
  cal := {x | AdmissibleState x.1.node ∧ AdmissibleState x.2.node ∧ EllipticTest s x.1.node x.2.node}
  closed := by
    rw [← isSeqClosed_iff_isClosed]
    intro x y hx h
    rw [nhds_prod_eq] at h
    exact ⟨AdmissibleState.tendsto (fun i => (hx i).1) h.fst, AdmissibleState.tendsto (fun i => (hx i).2.1) h.snd,
      EllipticTest.lim (fun i => (hx i).2.2) (NormalState.sqLim h.fst) (NormalState.sqLim h.snd)⟩
  calibrated h := ⟨h.left, h.right, h.ellipticTest⟩
  inj {x y} hx hy eq := NormalState.ext <| (hx.2.2.inj hy.2.2 hc hl hf
    x.1.here x.2.here y.1.here y.2.here).mpr (congrArg NormalState.node eq)
  swing {x y} hx hy :=
    let p := admissiblePair_run hc hx.1 hy.left
    let q := admissiblePair_run hc hx.2.1 hy.right
    let z := hx.2.2.ladder hy.ellipticTest hc x.1.here x.2.here y.1.here y.2.here
    ⟨p, q, ⟨p.left, q.left, z.1⟩, p.right, q.right, z.2⟩

end

variable [DigitScale.Facts]

lemma BitSplit.admissibleState_marker (C : BitSplit M) :
    AdmissibleState (highBits C.high (FullRegister.marker M α)) := by
  refine ⟨⟨(FullRegister.band_marker M α).highBits C.high_le, C.high_marker_normal⟩, ?_⟩
  have e := qIso_bitsChart M α (show C.high = C.L+M.N from rfl)
  rw [← finance_relabel_iff e, C.split_marker_high, relabel_anchor e,
    ← pack_anchor, finance_pack_iff]
  exact ⟨finance_of_mass (C.finite α) _ _, .refl _⟩

namespace Seed

variable [Microstates.Ready]
variable {L : ι → ℕ} {a b : FullRegister M Unit} (h : Seed L a b)

/-- The full edge relation. -/
structure FixedPair (x y : FullRegister M Unit) : Prop where
  left : RegisterBounds x
  right : RegisterBounds y
  cold : x ≤ b ⊔ a
  cold' : y ≤ b ⊔ a
  fast : MetricFixed h.eligible (pair x y)
  high : AdmissiblePair h.eligible (highBits h.bitSplit.high x) (highBits h.bitSplit.high y)

lemma fixedPair : h.FixedPair a b where
  left := h.custA
  right := h.custB
  cold := le_sup_right
  cold' := le_sup_left
  fast := h.fast
  high :=
    ⟨h.bitSplit.admissibleState_marker.above (highBits_mono h.bitSplit.high_le h.geA)
        (h.custA.band.highBits h.bitSplit.high_le).upper,
      h.bitSplit.admissibleState_marker.above (highBits_mono h.bitSplit.high_le h.geB)
        (h.custB.band.highBits h.bitSplit.high_le).upper,
      h.fast_high⟩

variable (hl : Lit M) [Return.Facts] [BoundsStable]

lemma fixedPair_iff (x y : MarkerState M Unit) :
    h.FixedPair x.node y.node ↔
      h.comparison.AdmissibleEdge (fixedEdges h.charged hl h.fits') (x, y) :=
  let e := h.projectionBase.fixed_iff (u := (x, y))
  ⟨fun l => ⟨⟨l.cold, l.cold'⟩, l.left, l.right, e.mpr l.fast, l.high⟩,
    fun l => ⟨l.first, l.second, l.le.1, l.le.2, e.mp l.fixed, l.high⟩⟩

variable {h}
include hl

lemma FixedPair.next {x y} (l : h.FixedPair x y) :
    ∃ z ≤ x, h.FixedPair z (x ⊓ y) := by
  have : CAT.UL.Free M.U := ⟨M.N, M.N_tendsto⟩
  obtain ⟨z, zx, l'⟩ := ProjectionComparison.meet ((h.fixedPair_iff hl ⟨_, l.left.here⟩ ⟨_, l.right.here⟩).mp l)
  exact ⟨z.node, zx, (h.fixedPair_iff ..).mpr l'⟩

end Seed
end BackwardExtension

/-! ## Signs and ascent -/

namespace BackwardExtension

open Growth.LimitState Register FullRegister Return Signs

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι}

structure StepBounds (x : FullRegister M Unit) : Prop where
  tight : Tight x
  maxwell : Maxwell M x

/-- Positive step, measured against the seed step μ → b. -/
structure PositiveStep (b x y : FullRegister M Unit) : Prop where
  lower : StepBounds x
  upper : StepBounds y
  le : x ≤ y
  pos : Pos x y
  cost : y.length - x.length = 1
  resolved : Resolved x y
  active_eq {z : MovingFlags.UltraGerm M.U ℂ} : M.K.log.Sub z →
    active x y z = active (marker M Unit) b z

@[expose] def ConjugateStep (b x y : FullRegister M Unit) : Prop := PositiveStep b (conj x) (conj y)

variable {b x y x' y' : FullRegister M Unit}

lemma stepBounds [Microstates.Ready] (h : RegisterBounds x) : StepBounds x := ⟨h.tight, h.maxwell⟩

lemma ConjugateStep.le (h : ConjugateStep b x y) : x ≤ y :=
  conj_le_conj.mp (PositiveStep.le h)

lemma PositiveStep.across (h : PositiveStep b x y) : ConjugateStep b (conj x) (conj y) := by
  rwa [ConjugateStep, conj_conj, conj_conj]

variable [DigitScale.Facts]

lemma StepBounds.inf (hx : StepBounds x) (hy : StepBounds y) : StepBounds (x ⊓ y) :=
  ⟨hx.tight.inf hy.tight, hx.maxwell.inf hy.maxwell⟩

lemma StepBounds.from_conj (h : StepBounds (conj x)) : StepBounds x := by
  rw [← conj_conj x]
  exact ⟨h.tight.conj, h.maxwell.conj⟩

lemma PositiveStep.swap {t : FullRegister M Unit} (hx : PositiveStep b x t) (hy : ConjugateStep b y t) :
    x ⊔ y = t ∧ PositiveStep b (x ⊓ y) y := by
  have ly := hy.le
  unfold ConjugateStep at hy
  have ry := hy.lower.from_conj
  obtain ⟨eq, res⟩ := corner hx.lower.tight ry.tight hx.upper.tight
    hx.lower.maxwell ry.maxwell hx.upper.maxwell hx.le ly hx.pos
    (by simpa only [conj_conj] using hy.pos.conj)
    hx.resolved (by simpa only [conj_conj] using hy.resolved.conj)
    (by
      refine ⟨1, ?_⟩
      rw [map_one, ← D_conj, D_of_le hy.le, hy.cost])
  exact ⟨eq, {
    lower := hx.lower.inf ry
    upper := ry
    le := inf_le_right
    pos := hx.pos.swap hx.lower.tight.band hx.upper.tight.band ry.tight.band ry.maxwell ly
    cost := by
      have val := valuation x y
      rw [eq] at val
      linarith [hx.cost]
    resolved := res.sub le_rfl inf_le_right ly
    active_eq hz := by
      rw [active_swap hx.lower.tight.band ry.tight.band hx.lower.maxwell ry.maxwell hz, eq]
      exact hx.active_eq hz
  }⟩

lemma diamond (b : FullRegister M Unit) : Diamond (PositiveStep b) (ConjugateStep b) where
  pos h := h.le
  neg h := h.le
  cross hx hy := by
    obtain ⟨eq, u⟩ := hx.swap hy
    refine ⟨eq, u, ?_⟩
    rw [ConjugateStep, inf_comm, conj_inf]
    exact (PositiveStep.swap hy hx.across).2

open Relation

lemma resolved_path (p : ReflTransGen (PositiveStep b) x y) : Resolved x y := by
  induction p with
  | refl => exact .refl _
  | tail p h ih => exact ih.trans h.resolved ((diamond b).close.pos p) h.le

omit [DigitScale.Facts] in
lemma conjugate_path (p : ReflTransGen (PositiveStep b) x y) :
    ReflTransGen (ConjugateStep b) (conj x) (conj y) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.across

lemma rectangle (p : ReflTransGen (PositiveStep b) x y) (real : conj y = y) :
    x ⊔ conj x = y ∧ Resolved (x ⊓ conj x) y := by
  have q := conjugate_path p
  have r := (resolved_path p).conj
  rw [real] at q r
  obtain ⟨eq, s, _⟩ := (diamond b).close.cross p q
  exact ⟨eq, (resolved_path s).trans r inf_le_right ((diamond b).close.neg q)⟩

variable [Microstates.Ready]

/-- Restrict both endpoints of a step to states satisfying the register bounds. -/
structure BoundedStep (R : FullRegister M Unit → FullRegister M Unit → Prop) (x y : FullRegister M Unit) : Prop where
  lower : RegisterBounds x
  upper : RegisterBounds y
  step : R x y

lemma boundedStep_diamond [BoundsStable] (b : FullRegister M Unit) :
    Diamond (BoundedStep (PositiveStep b)) (BoundedStep (ConjugateStep b)) where
  pos h := h.step.le
  neg h := h.step.le
  cross hx hy :=
    let ⟨e, u, v⟩ := (diamond b).cross hx.step hy.step
    let c := hx.lower.inf hy.lower
    ⟨e, ⟨c, hy.lower, u⟩, c, hx.lower, v⟩

namespace Seed

variable {L : ι → ℕ} {a : FullRegister M Unit} (h : Seed L a b)

include h

omit [DigitScale.Facts] in
lemma base_meet : a ⊓ b = marker M Unit := (inf_comm ..).trans h.meet

lemma start [BoundsStable] :
    BoundedStep (PositiveStep b) (a ⊓ b) b ∧ BoundedStep (ConjugateStep b) (a ⊓ b) a := by
  rw [h.base_meet]
  have c : RegisterBounds (marker M Unit) := h.base_meet ▸ h.custA.inf h.custB
  have r : PositiveStep b (marker M Unit) b :=
    ⟨stepBounds c, stepBounds h.custB, h.geB, h.pos, by rw [h.cost, add_sub_cancel_left],
      starts_resolved h.custB.band h.geB, fun _ => rfl⟩
  have s := r.across
  rw [conj_marker, h.flip] at s
  exact ⟨⟨c, h.custB, r⟩, c, h.custA, s⟩

lemma horizontal (hx : RegisterBounds x) (hy : RegisterBounds y) (l : x ≤ y) (g : y ≤ b ⊔ a) :
    Edge h.bitSplit.high x y where
  lower := hx.tight
  upper := hy.tight
  base := hx.maxwell
  peak := hy.maxwell
  le := l
  keeps := (intervalContraction_highBits h.bitSplit.high_le).length_sub (h.cold.gain h.bitSplit)
    ⟨hy.band.lower, g⟩ ⟨hx.band.lower, l.trans g⟩

variable [∀ i, (M.arena i).Buffered] [Return.Facts] (hl : Lit M)
include hl

lemma positiveStep_of_fixedPair (l : h.FixedPair x y) (u : h.FixedPair x' y') (le : x ≤ x')
    (v : PositiveStep b y y') : PositiveStep b x x' := by
  have bal : Balance M h.eligible := balance h.charged hl h.fits'
  have g : Square h.eligible h.bitSplit.high x x' y y' :=
    ⟨h.horizontal l.left u.left le u.cold, h.horizontal l.right u.right v.le u.cold',
      l.fast, u.fast, l.high⟩
  exact {
    lower := stepBounds l.left
    upper := stepBounds u.left
    le := le
    cost := by
      rw [← g.first.keeps, bal.length u.high, bal.length l.high, g.second.keeps]
      exact v.cost
    resolved := (bal.resolved h.bitSplit.N_le h.bitSplit.high_le l.high u.high le v.le).mpr v.resolved
    pos := g.pos h.modest h.bitSplit.high_le h.charged hl h.fits' v.pos
    active_eq hz := (g.active_eq h.modest h.bitSplit.high_le bal hz).trans (v.active_eq hz)
  }

lemma nonempty_descendingSequence [BoundsStable] : Nonempty (DescendingSequence b) := by
  obtain ⟨p, zero, g⟩ := (boundedStep_diamond b).weave h.FixedPair (fun l => l.next hl)
    (fun l u le v => ⟨l.left, u.left, h.positiveStep_of_fixedPair hl l u le v.step⟩)
    h.fixedPair h.start.2 h.start.1
  rw [h.base_meet] at zero
  have path (j) : ReflTransGen (PositiveStep b) (p j) (p 0) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact ih.head (g j).step
  have rect (j) := rectangle (path j) (by rw [zero, conj_marker])
  exact ⟨{
    p := p
    zero := zero
    anti := antitone_nat_of_succ_le fun j => (g j).step.le
    tight j := (g j).upper.tight
    maxwell j := (g j).upper.maxwell
    liftable j := (g j).upper.liftable
    pos j := (g j).step.pos
    cost j := (g j).step.cost
    normal j := by rw [zero]; exact (g j).upper.here.normal
    transverse j := (rect j).1
    resolved j := (rect j).2
    active_eq j := (g j).step.active_eq
  }⟩

end Seed
end BackwardExtension

theorem BackwardExtension.SequenceExistence.of_estimates [DigitScale.Facts] [Return.Facts] [Return.BoundsStable] :
    BackwardExtension.SequenceExistence where
  exists_sequence := by
    intro _ _ ι M _ hl L a b h
    exact h.nonempty_descendingSequence hl

end OAI.NumberTheory.Transcendence.Schanuel
