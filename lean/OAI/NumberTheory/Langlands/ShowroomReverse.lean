module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Back
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Compose
public import OAI.NumberTheory.Langlands.Low.Door.Tunnel
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbOp
import OAI.NumberTheory.Langlands.ThroughTransverse

/-! # Backstage along tunnels -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac WindowOp
open Low

variable [Wires.ExtensionKit.{0,0}] {A B : Cloud} [A.Central] [B.Central]

namespace Low.Door

open CategoryTheory.Langlands

variable {M N C : Ac.{0}} [Tensor M] [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  (F : TFun A.N M) (G : TFun M N) (H : TFun N (FB C))

omit [A.Central] [Wires.ExtensionKit] in
lemma rect_assoc {d} (hd : 0 < d) {X Y}
    (x : Sb (win d (H (G (F X))))) (y : Sb (win d (H (G (F Y))))) :
    (gadget ((F.seq G).seq H) hd).rectangle x y =
      (gadget (F.seq (G.seq H)) hd).rectangle x y := by
  rw [rect_seq,rect_seq,rect_seq, ← Mor.seq_push]
  change _ = (((eval H d).map (G.mul (F X) (F Y)).hom) ≫ₐ
    (eval H d).map (G.map (F.mul X Y).hom)).push _
  rw [← AF.map_seq]
  rfl

def reassoc (L : Door A (F.seq (G.seq H))) : Door A ((F.seq G).seq H) :=
  { L with
    cyl {d hd X u _} Y h := by
      change L.Pair hd ((gadget ((F.seq G).seq H) hd).rectangle u ⊤) _
      rw [rect_assoc]
      exact L.cyl Y h
    product f _ _ _ _ h k l := by
      rw [rect_assoc] at l ⊢
      exact L.product f h k l }

end Low.Door

namespace ArithmeticShtukas.Showroom

lemma oppSupport {d} {X : A.N} (p : Sb (A.W.eval d X)) {r} :
    A.op.R.SupportsSb (X := X.op) r p.op ↔ A.R.SupportsSb r p := by
  refine ⟨fun h m n e => ?_, A.R.supportsSb_op⟩
  have g := h e
  erw [A.R.moveSb_op,A.R.moveSb_op] at g
  rw [← Sb.unop_op (A.R.moveSb m p), g, Sb.unop_op]

omit [Wires.ExtensionKit] in
lemma oppMat {X Y : A.N.op} (f : A.op.W.Mat X Y) {r} :
    A.op.R.stored.Supports r f ↔ A.R.stored.Supports r (A.W.munop f) := by
  refine ⟨fun h m n e => ?_, fun h => ?_⟩
  · have g := congrArg A.W.outOp (h e)
    erw [A.R.outOp_move,A.R.outOp_move] at g
    exact congrArg Mor.unop g
  · exact A.R.supports_of_outOp fun _ _ e => congrArg Mor.op (h e)

end ArithmeticShtukas.Showroom

open ArithmeticShtukas.Showroom

lemma Cloud.Emb.Clear.op {e : A.Emb B} (h : e.Clear) : e.op.Clear where
  central := h.central.op
  mat_empty f := (oppMat _).trans ((h.mat_empty _).trans (oppMat f).symm)
  sub_empty {d X} p := by
    change A.N.op at X
    change Sb (A.W.eval d X.unop).op at p
    erw [← Sb.op_unop p,e.op_sub_op,oppSupport,h.sub_empty,oppSupport]
    rfl

variable {S : Stage A} {R : Stage B}

lemma ArithmeticShtukas.Showroom.Stage.Back.restrict (k : R.Back) {e : A.Emb B} (h : e.Clear) :
    (R.restrict h).Back := by
  refine ⟨Door.reassoc (A := A.op) e.F.op R.F.op FB.flip (k.minus.door.restrict h.op), ?_⟩
  intro d hd X u p
  change k.minus.door.Pair hd u.op (e.op.sub (d := d) (X := X.op) p.op) ↔ _
  erw [e.op_sub_op,k.pair]
  rfl

namespace Low.Door.Tunnel

variable (t : Door.Tunnel S.door R.door) (s : S.Back) (r : R.Back)

def op : Door.Tunnel s.minus.door r.minus.door where
  e := t.e.op
  clear := t.clear.op

lemma op_wash {d} {hd : 0 < d} {X} {u : S.Cut d X} (h : S.door.On hd u) :
    (t.op s r).wash hd (X := X.op) u.op = (t.wash hd u).op :=
  (((t.op s r).pair ((s.pair hd u _).mpr h.pair)).eq
    ((r.pair hd _ _).mpr (t.pair h.pair))).mp (t.e.op_sub_op _)

end Low.Door.Tunnel
end OAI.NumberTheory.Langlands
