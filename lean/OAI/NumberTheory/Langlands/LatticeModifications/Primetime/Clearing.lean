module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.SlotCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Signal

/-!
# Cohort KS-clearance on driven tests

Apply rerun tests for fixed phase and AOI (pose sequence and mask), uniformly
over packed cubes. Allow reruns and the Era to choose quite different cuts on
Delta; the general spot declaration aligns them, by saturation, just for this
AOI. This is enough for reflected edge and PP tests. The Delta lining itself
requires agreement at each fixed kernel mask separately (not uniform tests on
all masks).

This completes the raw-slot Primetime ABI assuming CI availability (DeltaCI).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology Wage

section

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
  {C : Calendar} {T : C.Track}
  {P : Program T.era C.viewer Z}
  {p : ∀ e, Sleeve.Plan (T.row e) (C.v e) Z}
  {n : ℕ}

namespace Screenplay

variable (h : Screenplay P p)
include h

section

variable [C.U.CI] [DeltaCI]
  {a : Bool} {x : Vtx n → Qty} {u : Vtx n → ℚ}
  {B : Cuisine.Box C.machine n}

variable (verts : ∀ t, Scheduled P a (x t) (u t) (B.obj t))
  (inc : ∀ s t, Edge s t → x s ≤ x t)

include verts inc

private theorem line (z : Z) (s t : Vtx n) (k : Edge s t) :
    ((h.caption (verts s)).blend z).delta.Line ((h.caption (verts t)).blend z).delta
      (P.actMap z (x s) (x t) (B.edge s t k))
      (fun j : C.Row =>
        (p j.1).actMap j.2 z (x s) (x t) ((snipBox C.replay B j).edge s t k)) :=
  ((h.caption (verts s)).blend z).line_act ((h.caption (verts t)).blend z)
    ((h.caption (verts s)).line (h.caption (verts t)) (B.edge s t k))
    (h.edges (verts s) (verts t) (inc _ _ k) _)

private theorem clearing {d : C.Row → ℝ} {c : ℝ}
    (lim : Tendsto d C.frame.f (𝓝 c))
    (small : ∀ z (ε : ℝ), 0 < ε → ∀ᶠ j : C.Row in C.frame.f,
      (p j.1).Previewed j.2 z a x u (snipBox C.replay B j) (ε * d j)) :
    P.Clears (cohort P p) a x u B where
  edges s t k := by
    have e := (h.caption (verts s)).line (h.caption (verts t)) (B.edge s t k)
    constructor
    · intro z
      refine (e.push ((h.caption (verts s)).mask z)).le ((h.caption (verts t)).mask z) ?_
      exact (h.edges (verts s) (verts t) (inc _ _ k) (B.edge s t k)).mono fun _ h => h z
    · refine (e.push (h.ep_spec (verts s))).le_of_spill (h.ep_spec (verts t))
        (weighted_zero _ lim (fun _ => (len _).nonneg _) ?_)
      exact fun ε pos => (small ⊥ ε pos).mono fun _ g => g.epic_edge s t k
  carries z s t k := by
    refine ((h.line verts inc z s t k).push (h.cohort_spec (verts s) z)).le_of_spill
      (h.cohort_spec (verts t) z) (weighted_zero _ lim (fun _ => (len _).nonneg _) ?_)
    exact fun ε pos => (small z ε pos).mono fun _ g => g.spot_edge s t k
  clears z k := by
    refine clears (fun t => ((h.caption (verts t)).blend z).delta) (h.line verts inc z)
      (fun t => h.cohort_spec (verts t) z) (fun t => Title.bot _) k
      (weighted_zero _ lim (fun _ => (len _).nonneg _) ?_)
    exact fun ε pos => (small z ε pos).mono fun _ g => g.small k

end

variable [C.U.CI] [DeltaCI] {b : Bool} {w : Qty} {r : ℚ}

private theorem drives (turn : (P.side b).turn w r)
    (l : Roll C)
    (test : ∀ᶠ e in C.V.f, (p e).Courts (C.J e) b w r (l e)) :
    P.Drives (cohort P p) b w r (broadcast l) := by
  intro n hn a x u same lease step Y Q f pay A m E c pack
  have verts t : Scheduled P a (x t) (u t) ((strideBox f A E).obj t) :=
    ⟨lease _, _, _, _, _, pack.slot _, rfl⟩
  have sig := h.signal turn
  have inc s t (k : Edge s t) : x s ≤ x t := by
    rw [(step _ _ k).1]
    exact le_add_of_nonneg_right sig.nonneg
  obtain ⟨d,lim,rows⟩ := packed_rows C.row_holds h.pad pack
  refine h.clearing verts inc lim ?_
  intro z ε pos
  apply C.V.eventually_bind.mpr
  filter_upwards [sig.promo, test, eventually_all.mpr (fun t => h.lease (lease t)),
    C.V.eventually_bind.mp (rows.and (sig.paid pay))] with e stepper bench lease both
  filter_upwards [both, bench (lt_of_le_of_lt stepper.1 hn) z a x u same lease step ε pos]
    with i ok test
  exact test ok.2 ok.1

theorem airs : P.Airs (cohort P p) where
  covers lease _ _ _ _ slot z :=
    h.covers ⟨lease,_,_,_,_,slot,rfl⟩ z
  exact_price lease := h.price lease
  carrier lease lease' := h.carrier lease lease'
  capacity lease lease' := h.capacity lease lease'
  drivers {b w r} turn := by
    have sig := h.signal turn
    have issues : ∀ᶠ e in C.V.f, ∃ l : ℕ → Baton (C.M e),
        ((p e).side b).Offers (C.J e) w r l ∧ (p e).Courts (C.J e) b w r l := by
      filter_upwards [h.preview, sig.promo] with e go earn
      exact go.issues earn.2
    have : ∀ e, Nonempty (ℕ → Baton (C.M e)) := fun _ => ⟨fun _ _ _ _ => False⟩
    obtain ⟨l, roll⟩ := C.V.eventually_exists.mp issues
    exact ⟨broadcast l, sig.rounds (roll.mono fun _ h => h.1),
      h.drives turn l (roll.mono fun _ h => h.2)⟩

end Screenplay

end

theorem air_of_delta [DeltaCI] : AirAPI where
  onAir h := ⟨_, h.airs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
