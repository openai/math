/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Matrix
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC}
set_option synthInstance.maxSize 4096

structure Board (S : Obj.{0}) (X : C.Obj) where
  seat : zMat S → X.End
  mount : zMat S → zMat S → X.Aut
  seat_legal : Legal seat
  mount_legal : Legal mount

structure Dial (S : Obj.{0}) (X : C.Obj) where
  fire : (S ⟶ᵢ fixed ℤ) → X.Aut
  fire_legal : Legal fire

variable {S : Obj.{0}} {X : C.Obj}

instance : Law (Board S X) (((internalSpace Dyn.{0}).hom C.zoneSpace).prod
    ((internalSpace Dyn.{0}).hom ((internalSpace Dyn.{0}).hom C.zoneSpace))) :=
  Law.pull (fun b => (b.seat,b.mount))

instance : Law (Dial S X) ((internalSpace Dyn.{0}).hom C.zoneSpace) :=
  Law.pull Dial.fire

instance : AllLegal (Board S X) :=
  ⟨fun b I => ⟨b.seat_legal I,b.mount_legal I⟩⟩

instance : AllLegal (Dial S X) :=
  ⟨fun d => d.fire_legal⟩

instance : CoeFun (Dial S X) (fun _ => (S ⟶ᵢ fixed ℤ) → X.Aut) :=
  ⟨Dial.fire⟩

@[legal] theorem Dial.legal_fire : Legal (@Dial.fire G _ C) := by
  legal_intro I S hS X hX d hd
  exact hd

@[legal] theorem Dial.legal_mk : Legal (@Dial.mk G _ C) := by
  legal_intro I S hS X hX d hd a ha
  exact hd

namespace Board

@[legal] theorem legal_seat : Legal (@seat G _ C) := by
  legal_intro I S hS X hX b hb
  exact hb.1

@[legal] theorem legal_mount : Legal (@mount G _ C) := by
  legal_intro I S hS X hX b hb
  exact hb.2

@[legal] theorem legal_mk : Legal (@mk G _ C) := by
  legal_intro I S hS X hX a ha b hb c hc d hd
  exact ⟨ha,hb⟩

variable (b : Board S X) (d : Dial S X) (a : ℤˢ)
  {m : ℕˢ} (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ)

def shift : X.Aut :=
  b.mount (hpShift x z) (hpShift x (-z))

/-- Polynomial part of synthesis. -/
def turn : X.Aut :=
  (d (a • hpNode x))⁻¹ * b.shift x (-z) * d (a • hpNode x)

/-- Synthetic motion by `a*z` using a chunk of stride `a` on port `x`. -/
def synth : X.Aut :=
  d (a • z) * b.turn d a x z

@[legal] theorem legal_shift : Legal (@shift G _ C) := by unfold shift; legal
@[legal] theorem legal_turn : Legal (@turn G _ C) := by unfold turn; legal
@[legal] theorem legal_synth : Legal (@synth G _ C) := by unfold synth; legal

/-- Interface for a working range of spectator matrices. -/
structure Covers [HIdx S] (ok : zMat S → Prop) : Prop where
  cheap {P} : zHt P ≼ 1 → ok P
  add {P Q} : ok P → ok Q → b.seat (P+Q) = b.seat P + b.seat Q
  mul {P Q} : ok P → ok Q → b.seat (P*Q) = b.seat P * b.seat Q
  one : b.seat 1 = 1
  mount {P Q} : ok P → ok Q → P*Q=1 → Q*P=1 → (b.mount P Q).hom = b.seat P

namespace Covers

variable [HIdx S] {b} {ok : zMat S → Prop} (h : b.Covers ok)
include h

lemma weaken {ok' : zMat S → Prop} (hc : ∀ {P}, zHt P ≼ 1 → ok' P)
    (hw : ∀ {P}, ok' P → ok P) : b.Covers ok' :=
  ⟨hc, fun hp hq => h.add (hw hp) (hw hq),
    fun hp hq => h.mul (hw hp) (hw hq), h.one, fun hp hq => h.mount (hw hp) (hw hq)⟩

lemma slim : b.Covers (fun P => zHt P ≼ 1) := h.weaken id h.cheap

lemma ok_zero : ok 0 := h.cheap (by rw [zHt_zero]; trop)
lemma ok_one : ok 1 := h.cheap (by rw [zHt_one]; trop)

lemma zero : b.seat 0 = 0 := by simpa using (h.add h.ok_zero h.ok_zero).symm

lemma shift {x : HP S (HFin m)} {z : S ⟶ᵢ fixed ℤ}
    (hP : ok (hpShift x z)) (hQ : ok (hpShift x (-z))) (hz : hpFree x z) :
    (b.shift x z).hom = b.seat (hpShift x z) := by
  have hz' : hpFree x (-z) := by
    standardize with hz
    exact hz.map (-·)
  exact h.mount hP hQ (by rw [← hpShift_add _ _ _ hz',add_neg_cancel,hpShift_zero])
    (by rw [← hpShift_add _ _ _ hz,neg_add_cancel,hpShift_zero])

end Covers
end Board
end OAI.NumberTheory.RankCircuits.Pas
