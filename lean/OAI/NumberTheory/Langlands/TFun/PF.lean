module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
public import OAI.NumberTheory.Langlands.DistribFrame

/-!
# Form operations over a generic realization

If F realizes wires at generic objects, take biproducts, tensors, etc.
of forms in wire coordinates. Coherence by transport in frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TFun

open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac} [Tensor C] {R : Arith}
    {X Y Z W : C} (F : TFun C R.G)

/-- Unit form, over F. -/
def pfUnit : Form (F (tUnit C)) :=
  R.unit.form.reframe F.unit

def pfBip (L : Form (F X)) (M : Form (F Y)) : Form (F (bip X Y)) :=
  (L.bip M).reframe (F.bipIso X Y).symm

def pfMul (L : Form (F X)) (M : Form (F Y)) : Form (F (X ⊗ₒ Y)) :=
  (L.tensor M).reframe (F.mul X Y)

variable {A B : R.G}

/-- Form in a frame. -/
def InFrame (L : Form (F X)) (i : IsoA (F X) A) (L' : Form A) : Prop :=
  L.reframe i = L'

theorem inFrame (L : Form (F X)) : F.InFrame L (.refl _) L :=
  L.reframe_refl

theorem unit_inFrame : F.InFrame F.pfUnit F.unit.symm R.unit.form := by
  rw [InFrame, pfUnit, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]

namespace InFrame

variable {F} {i : IsoA (F X) A} {j : IsoA (F Y) B}
    {L : Form (F X)} {M : Form (F Y)} {L' : Form A} {M' : Form B}

theorem bip (h : F.InFrame L i L') (k : F.InFrame M j M') :
    F.InFrame (F.pfBip L M) (F.bipFrame i j) (L'.bip M') := by
  unfold InFrame at *
  rw [pfBip, AF.bipFrame, Form.reframe_trans,
    ← Form.reframe_trans _ (F.bipIso X Y).symm,
    IsoA.symm_trans_self, Form.reframe_refl, ← Form.bip_reframe, h, k]

theorem mul (h : F.InFrame L i L') (k : F.InFrame M j M') :
    F.InFrame (F.pfMul L M) (F.mulFrame i j) (L'.tensor M') := by
  unfold InFrame at *
  rw [pfMul, STFun.mulFrame, Form.reframe_trans,
    ← Form.reframe_trans _ (F.mul X Y),
    IsoA.self_trans_symm, Form.reframe_refl, ← Form.tensor_reframe, h, k]

theorem change_frame (h : F.InFrame L i L') (k : F.InFrame M j M')
    {e : IsoA X Y} {e' : IsoA A B}
    (he : F.atMor i j e.hom = e'.hom)
    (hf : L'.reframe e' = M') : L.reframe (F.iso e) = M := by
  have sq : (F.iso e).trans j = i.trans e' := IsoA.ext ((F.atMor_eq_iff ..).mp he)
  unfold InFrame at h k
  have h' : (L.reframe (F.iso e)).reframe j = M' := by
    rw [← Form.reframe_trans, sq, Form.reframe_trans, h, hf]
  exact ((Form.reframe_eq_iff_reframe_symm _).mp h').symm.trans
    ((Form.reframe_eq_iff_reframe_symm _).mp k)

end InFrame

end OAI.NumberTheory.Langlands.TFun
