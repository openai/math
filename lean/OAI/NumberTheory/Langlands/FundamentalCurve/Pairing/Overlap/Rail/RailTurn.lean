module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Spin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.AF.AFIso

/-! # Translating the lattice -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

namespace Rail
variable (r : Rail W R) {X Y : W.C}

def turn (s : Spin X) (x : r.Page X) : r.Page X :=
  let e := r.gen.iso s.toIsoA
  let y := x.val.reframe e
  ⟨y, Form.edist_lt_top.mpr (by
    rw [← e.inv_hom]
    apply lt_of_le_of_lt (Form.pole_seq y x.val ..)
    rw [Form.pole_eq_zero.mpr (x.val.integral_reframe_inv e), zero_add]
    exact r.finite s.rat x (r.base X))⟩

lemma turn_val (s : Spin X) (x : r.Page X) :
    (r.turn s x).val = x.val.reframe (r.gen.iso s.toIsoA) := rfl

lemma turn_degree (s : Spin X) (x : r.Page X) :
    (r.meter X).d (r.turn s x) = (r.meter X).d x :=
  Form.deg_reframe ..

lemma turn_mono (s : Spin X) : Monotone (r.turn s) :=
  fun _ _ h => Form.reframe_mono h _

variable [W.Laws]

lemma turn_trivial (x : r.Page X) : r.turn (.trivial X) x = x := by
  apply Form.Component.ext
  rw [turn_val, Spin.trivial, r.gen.iso_refl, Form.reframe_refl]

lemma turn_trans (s t : Spin X) (x : r.Page X) :
    r.turn (s.trans t) x = r.turn t (r.turn s x) := by
  apply Form.Component.ext
  rw [turn_val, turn_val, turn_val, Spin.trans, r.gen.iso_trans, Form.reframe_trans]

lemma rev_turn (s : Spin X) (x : r.Page X) : r.turn s.rev (r.turn s x) = x := by
  rw [← turn_trans, Spin.trans_rev, turn_trivial]

lemma turn_rev (s : Spin X) (x : r.Page X) : r.turn s (r.turn s.rev x) = x := by
  rw [← turn_trans, Spin.rev_trans, turn_trivial]

def swivel (s : Spin X) : r.Page X ≃o r.Page X where
  toFun := r.turn s
  invFun := r.turn s.rev
  left_inv := r.rev_turn s
  right_inv := r.turn_rev s
  map_rel_iff' := ⟨fun h => by
    simpa only [rev_turn] using r.turn_mono s.rev (show r.turn s _ ≤ r.turn s _ from h),
    fun h => r.turn_mono s h⟩

lemma turn_sup (s : Spin X) (x y : r.Page X) :
    r.turn s (x ⊔ y) = r.turn s x ⊔ r.turn s y :=
  map_sup (r.swivel s) ..

lemma turn_inf (s : Spin X) (x y : r.Page X) :
    r.turn s (x ⊓ y) = r.turn s x ⊓ r.turn s y :=
  map_inf (r.swivel s) ..

lemma turn_gain (s : Spin X) (x y : r.Page X) :
    (r.meter X).gain (r.turn s x) (r.turn s y) = (r.meter X).gain x y := by
  unfold Meter.gain
  rw [← turn_sup, turn_degree, turn_degree]

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
