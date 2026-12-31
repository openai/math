module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Sealed
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tatted.TattedRect

/-!
# Tatted currencies

Passive transfer from a receipt on sigils to a paid battery payload.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise

open scoped Ac
open Supply Pair Slot

variable {D : Ac} [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [AllLengths D]

theorem tatted_op {N : Ac} [Tensor N] {W : WireSys N} {F : TFun N.op D}
    (e : W.op.Emb F.wireSys) {X Y Z : N}
    (i : IsoA (X ⊗ₒ Y) Z) (p : W.pred Z) (t : Tatted (W.pre i.hom p)) :
    Sealed (realize F (L := X.op) (R := Y.op) i.inv.op) (e (W.toOp _ p)) := by
  let x := W.toOp _ (W.pre i.hom p)
  have key : W.op.map i.inv.op x = W.toOp _ p := by
    rw [← W.toOp_pre, ← W.pre_seq, i.inv_hom, W.pre_aid]
  refine ⟨_,(t.toOp.emb e).rectApprox F,?_⟩
  unfold realize
  rw [Mor.seq_push, (F.mul ..).hom_epic.push_pull, ← key, e.app_map]
  rfl

variable {K : Type} [Field K] [NumberField K] {B : Backdrop} {S : FieldSetup K}
  {g : Foundry B S} {F : TFun B.N.op D} {W : WireSys B.N}

/-- Tatted receipt on sigils after physical transportation. -/
def Reads (X Y Z : Sigils) (p : B.Cuts S W Z) : Prop :=
  CatWords X Y Z ∧
    (Tatted (W.pre ((B.lib S).mul X Y Z) p) ∨
      Tatted (W.pre ((B.lib S).mul Y X Z) p))

def token (g : Foundry B S) {Z : Sigils} (p : B.Cuts S W Z) :
    W.op.pred (g.lib.v Z) :=
  W.op.ten.cyl _ (W.toOp ((B.lib S).v Z) p)

omit [AllLengths D] in
lemma Sealed.swap {C : Ac} [Tensor C] (F : TFun C D) {X Y Z : C}
    (m : Mor (X ⊗ₒ Y) Z) (n : Mor (Y ⊗ₒ X) Z) (eq : m = (tBraid ..).hom ≫ₐ n)
    {p : Sb (F Z)} (h : Sealed (realize F m) p) : Sealed (realize F n) p := by
  obtain ⟨x,a,rfl⟩ := h
  refine ⟨_,a.swap,?_⟩
  unfold realize
  rw [← Mor.seq_push, ← Mor.seq_assoc, eq, AF.map_seq, ← F.braid, Mor.seq_assoc]

/-- Passive receipt claim. -/
theorem coin (e : W.op.Emb F.wireSys) (r : g.Ready)
    {X Y Z : Sigils} {p : B.Cuts S W Z} (h : Reads X Y Z p) :
    Sealed (realize F (g.lib.mul X Y Z)) (e (token g p)) := by
  have hz : Z ⊆ Z := by rfl
  have pay : Sealed (realize F ((B.lib S).op.mul X Y Z)) (e (W.toOp _ p)) := by
    rcases h.2 with k|k
    · rw [(r.library Z).op_mul h.1 hz]
      exact tatted_op e _ _ k
    · refine Sealed.swap F _ _ ((r.library Z).op.braid h.1.symm hz) ?_
      rw [(r.library Z).op_mul h.1.symm hz]
      exact tatted_op e _ _ k
  have claim : e (token g p) = _ := e.app_cyl _ (W.toOp ((B.lib S).v Z) p)
  rw [claim]
  exact pay.on_pad ((r.ribbon Z).mul_iso h.1 hz)

/-! ## Shot: firing onto cells

Take a right payload with one extra auxiliary. Bill along an actual
family of packets: keeping the square for coin/product separate from the square
for packing.
-/

open Stereo
variable {s : g.Shop}

abbrev payload (z : Sight s W) (p : z.cut) : W.op.pred z.shot.src :=
  W.op.ten.cyl _ (token g p)

/-- Passive subobject of the paid cell: horizontal contraction followed by firing. -/
def flash (z : Sight s W) {G : TFun z.x.a.B.N D}
    (e : W.op.Emb (z.x.wire.seq G).wireSys) (p : z.cut) : Sb (G z.shot.cell) :=
  (G.map z.shot.fire).push (e (payload z p))

abbrev peer (z : Sight s W) (A : Tokens) (X : B.N.op) : Sight s W :=
  { z with A, X }

variable {z : Sight s W} {A L : Tokens} {X Y : B.N.op}

theorem credit {G : TFun z.x.a.B.N D} (e : W.op.Emb (z.x.wire.seq G).wireSys)
    (r : g.Ready) (p : z.cut)
    (m : Mor ((peer z A X).shot.cell ⊗ₒ (peer z L Y).shot.cell) z.shot.cell)
    (n : IsoA (X ⊗ₒ Y) z.X)
    (d : Reads (peer z A X).w (peer z L Y).w z.w p)
    (c : CatWords A L z.A)
    (bill : Pane
      (realize z.x.wire (g.lib.mul (peer z A X).w (peer z L Y).w z.w))
      (z.shot.gear.mul c.add) (z.shot.x.bill z.r A) (z.shot.x.bill z.r L) (z.shot.x.bill z.r z.A))
    (cell : Pane (zip (z.shot.gear.mul c.add) (realize z.x.wire n.hom))
      m (peer z A X).shot.launch (peer z L Y).shot.launch z.shot.launch) :
    Sealed (realize G m) (flash z e p) := by
  let x := peer z A X
  let y := peer z L Y
  let cost := g.lib.mul x.w y.w z.w
  let joint := zip cost n.hom
  let money := realize z.x.wire joint
  have base : Sealed (realize G money) (e (payload z p)) := by
    have h : e.app (X := g.lib.v z.w ⊗ₒ z.X) (payload z p) = _ := e.app_cyl z.X (token g p)
    rw [show realize G money = _ from (realize_seq z.x.wire G joint).symm, h]
    exact (coin e r d).on_pad n.hom_isIso
  have fire : Pane money m x.shot.fire y.shot.fire z.shot.fire :=
    (Pane.mul_inv cost n.hom z.x.wire).seq ((bill.spectator _).seq cell)
  exact base.push _ _ _ (fire.map G)

end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
