module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Rose.Stem
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond
import OAI.NumberTheory.Langlands.LatticeModifications.Single.Resonance
import OAI.NumberTheory.Langlands.LatticeModifications.Single.Breeze

/-!
# Restrict direction inventories in a booking

Transfer the booking credential (`Bond`) to any narrowing
at a pair of palettes retaining both hubs (`Rose`).

* The career Resonance and the earned fee use the indicated
  direction widths (so narrower widths suffice).
* `Active` for narrower markers via `NarrowAPI`.
* Even for backing via a jump to a global mirror appointment:
  restrict on both sides and retain crossing.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single.Rose

open PIT Supply ArithmeticIntersections Arith Solo ArithmeticShtukas Choreo Cuisine Tide

set_option autoImplicit false

private theorem charge
    {I : Type} {M : Machine I} {p : Lamps M}
    [Serre.Available.{0}]
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {s : PIT.Station I} {r : Recipe s.U p Z}
    {wide} {u v : Qty → Z → ℝ} (h : r.Good s wide v)
    (e : ∀ x, wide x → u x = v x) : r.Good s wide u where
  earns w sw := by rw [e _ w]; exact h.earns w sw
  sends := h.sends

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {I : Type} {U : UFrame I} {d : Deck U}

theorem trimRank
    {p : Pulp W} {F G : Face} {m}
    (ne : F.Nonempty) (s : F ⊆ G) (h : p.RankDeck G d m) : p.RankDeck F d m :=
  { h with ne, covers := fun _ ha => s.trans (h.covers _ ha) }

variable {P : Stay W} {a : S.QuakeShape}
  {t : Terrain P.l fun _ => a} {θ : Tune P.l a} {j : ℚ}
  {G F : Face} (R : Rose θ G F)

private theorem smaller : R.tune.pair.face.Nonempty :=
  ⟨_, Finset.mem_union_left F R.left_hub⟩

private theorem fee {x} (hx : (R.tune.high j).Wide x) :
    P.fee t R.tune j x = P.fee t θ j x :=
  congrArg (· / P.vol^2) (R.price t hx.1.supports)

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {m : (P.seat.script.theme I).Records} {r : (P.role d m).sheets}
  [NarrowAPI]

theorem booked (h : P.Booked t θ j U d m r) :
    P.Booked t R.tune j U d m r := by
  have q := h.claim
  have e := R.leaf q.lo
  have s := R.sound q.lo
  have w := R.wide q.lo
  have high : Async _ _ _ _ := e.wavy w q.high
  refine ⟨trimRank R.smaller R.sub h.rank, h.ci, {
    face := rfl
    ready := e.ready q.ready
    lo := s
    hi := s
    covers := .refl _
    active := NarrowAPI.active q.ready e s w ⟨q.active.live, q.active.kept⟩ high
    high := high
    good := charge (e.whole.good w q.good) ?_
    resonates := ?_ }⟩
  · intro x hx
    rw [R.fee hx]
  · exact e.whole.resonates q.resonates w (fun _ hx => R.price _ hx.1.supports)

theorem curtain {y s} (h : P.Curtain t θ j U d m y s) :
    P.Curtain t R.tune j U d m y s := by
  have e := R.leaf h.booked.claim.lo
  exact { h with
    rank := trimRank R.smaller R.sub h.rank
    ready := e.ready h.ready
    booked := booked (P := P.shadow t y) R h.booked
    air := { h.air with
      src := h.air.src.imp fun _ => e.whole.age
      tgt := h.air.tgt.imp fun _ => e.whole.age
      rate := (P.pulp t).project_rate .. }
    plug := plugs _ h.plug }

theorem bond {C} (q : P.Bond t θ j U d m r C) :
    P.Bond t R.tune j U d m r C := by
  have e := R.leaf q.sound
  have s := R.sound q.sound
  have w := R.wide q.sound
  have high : Async _ _ _ _ := e.wavy w q.high
  refine {
    rank := trimRank R.smaller R.sub q.rank
    ci := q.ci
    ready := e.ready q.ready
    sound := s
    active := NarrowAPI.active q.ready e s w ⟨q.active.live, q.active.kept⟩ high
    high := high
    good := charge (e.whole.good w q.good) ?_
    back := q.back.imp (fun p => ⟨p.1, R.booked p.2⟩) ?_ }
  · intro x hx
    rw [R.fee hx]
  · rintro ⟨_, _, p, c⟩
    exact ⟨_, _, R.curtain p, e.whole.cross c w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Single.Rose
