/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Arcs
public import OAI.NumberTheory.RankCircuits.Collision.Desk
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Routes
public import OAI.NumberTheory.RankCircuits.Assembly.Keyhole

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


namespace Compass
open Square Igneous Freeze VF ScaleSeq Por Assembly Window SQ Eng

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

lemma dial_small {m : Scale} (hm : QS 10000 ≤ m) : m.Small R.dial.Arc :=
  Scale.small_hFin (by trop [R.dial_mod])

include R in
lemma living (q : Strip) : z.main.Live (q.slot ε) := by
  have e := R.tangent
  have a : (q.slot ε).Good gS := q.slot_good e.1 (by trop) (by trop)
  trop

variable {I E : Type} (L : Layout I E) (leg : L.Legal (airspace z)) (j : L.d.Run)
include leg



def trip (e : E) : (L.board z j ε).Edge z.torque :=
  let C := L.chart R.dial e
  { low := (L.step e).low
    high := (L.step e).high
    p := C.prime
    n := std (ppow C.p)
    limited := Archive.numStd _
    has := std_has _ _
    coat := clean_coat (leg.edges e).1
    ne := clean_not₀ (leg.edges e).1
    lowLive := R.living C.q
    highLive := R.living C.r
    Arc := C.Post
    small := @Chart.small _ C _ (R.dial_small (by trop))
    lo := fun x => C.lowSlot ε (ival x)
    hi := fun x => C.highSlot ε (ival x)
    legal_lo := by legal
    legal_hi := by legal
    sub_lo := fun x => C.low_sub (C.posted x)
    sub_hi := fun x => C.high_sub (C.posted x)
    pair := fun x => R.hit_pair C (C.posted x)
    disjoint := by
      intro x y h
      rw [Slot.Apart, C.lowSlot_I (C.posted x), C.lowSlot_I (C.posted y)]
      exact L.low_apart leg R.dial e e rfl _ _ (C.posted x) (C.posted y)
        (fun k => h (ival_inj (congrArg Prod.snd k))) }


def trips : (L.board z j ε).Routes z.torque E where
  edge := R.trip L leg j
  injective a b k := by
    simp only [Prod.mk.injEq] at k
    have p : (L.step a).q.1 = (L.step b).q.1 := std_injective k.1
    have s := (leg.route a b p).2 (Or.inl k.2.2.1)
    exact leg.injective (Step.mk.injEq .. |>.mpr ⟨s,k.2.2⟩)
  compatible a b k := by
    have h := leg.route a b (std_injective k)
    exact ⟨h.1,fun e => congrArg (fun p => std (ppow p)) (h.2 e)⟩

end Compass
end OAI.NumberTheory.RankCircuits.Collision
