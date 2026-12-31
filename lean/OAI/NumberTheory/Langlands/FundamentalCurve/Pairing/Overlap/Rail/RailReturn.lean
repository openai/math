module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.TurnPrice

/-! # Return estimates under split inclusions or split surjections -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

namespace Rail
variable (r : Rail W R) {X Y : W.C}
variable [W.Laws] (c : Corner X Y)
    (hi : W.score.rat c.i) (hp : W.score.rat c.p)
include hi hp

lemma sub_return (x x' : r.Page Y) (y y' : r.Page X) :
    (r.meter Y).gain x' x ≤
      r.cost c.i x y + (r.meter X).gain y' y + r.cost c.p y' x' := by
  have e : c.i ≫ₐ aid X ≫ₐ c.p = aid _ := by rw [Mor.aid_seq,c.ip]
  have h := (W.clear_aid X).rat
  rw [← aid_cost, ← aid_cost, ← e, add_assoc]
  exact (r.seq hi (W.seq.rat h hp) x y _).trans
    (add_le_add le_rfl (r.seq h hp _ y' _))

lemma quot_return (x x' : r.Page Y) (y y' : r.Page X) :
    (r.meter Y).gain x x' ≤
      r.cost c.p y x + (r.meter X).gain y y' + r.cost c.i x' y' :=
  (r.sub_return c hi hp x' x y' y).trans_eq (by ac_rfl)

lemma sub_far (s : Spin X) (t : Spin Y) (h : t.hom ≫ₐ c.i = c.i ≫ₐ s.hom)
    (x x' : r.Page Y) (y y' : r.Page X) :
    (r.meter Y).gain (r.turn t x') x ≤
      r.cost c.i x y + (r.meter X).gain (r.turn s y') y + r.cost c.p y' x' := by
  rw [← r.turn_rev t x, ← r.turn_rev s y, r.turns t s h, turn_gain,turn_gain]
  exact r.sub_return c hi hp ..

lemma quot_far (s : Spin X) (t : Spin Y) (h : s.hom ≫ₐ c.p = c.p ≫ₐ t.hom)
    (x x' : r.Page Y) (y y' : r.Page X) :
    (r.meter Y).gain x (r.turn t x') ≤
      r.cost c.p y x + (r.meter X).gain y (r.turn s y') + r.cost c.i x' y' := by
  rw [← r.turn_rev t x, ← r.turn_rev s y, r.turns s t h, turn_gain,turn_gain]
  exact r.quot_return c hi hp ..

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
