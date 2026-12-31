module

public import OAI.NumberTheory.Langlands.Clear
public import OAI.NumberTheory.Langlands.Low.Door.Step

/-! # Door on embedded actors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands
open scoped Ac

private lemma graph_push_desc {C D : Ac} [Abel D] (F : AF C D) {X Y Z : C}
    (f : Mor (F X) (F Y)) (g : Mor X Z) (h : Mor Y Z) :
    (F.map g + f ≫ₐ F.map h).range =
      (F.map (bip.desc g h)).push (F.graphSb f) := by
  rw [AF.graphSb_eq_range,← Mor.range_seq,Mor.add_seq,Mor.seq_assoc,
    ← AF.map_seq,← AF.map_seq,bip.inl_desc,bip.inr_desc]

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] {d : ℝ}

lemma rect_seq {M N : Ac.{0}} [Tensor M] [Tensor N]
    (T : TFun M N) (F : TFun N (FB C)) (hd : 0 < d) {X Y : M}
    (u : Sb (win d (F (T X)))) (v : Sb (win d (F (T Y)))) :
    (gadget (T.seq F) hd).rectangle u v =
      ((eval F d).map (T.mul X Y).hom).push ((gadget F hd).rectangle u v) :=
  Mor.seq_push ..

variable [Wires.ExtensionKit.{0,0}] {A B : Cloud} [A.Central] [B.Central]
  {F : TFun B.N (FB C)} {e : A.Emb B} (K : Door B F)

omit [A.Central] in
lemma pair_graph {hd : 0 < d} {X Y : A.N}
    {f : Mor (win d (F (e.F X))) (win d (F (e.F Y)))}
    {g : Mor (A.W.eval d X) (A.W.eval d Y)} (h : K.Arrow hd f (e.arr g)) :
    K.Pair hd ((eval (e.F.seq F) d).graphSb f) (e.sub ((A.W.eval d).graphSb g)) := by
  rw [AF.graphSb_eq_range,AF.graphSb_eq_range,e.sub_range,e.arr_add,e.arr_eval,
    e.arr_seq,e.arr_eval]
  let i : Mor (e.F X) _ := e.F.map (bip.inl (Y := Y))
  let j : Mor (e.F Y) _ := e.F.map (bip.inr (X := X))
  have k := K.push (bip.desc i j) h.pair
  simp only [← graph_push_desc] at k
  exact k

def restrict (he : e.Clear) : Door A (e.F.seq F) where
  Pair hd _ u p := K.Pair hd u (e.sub p)
  free_iff hd _ p := (he.sub_empty p).symm.trans (K.free_iff hd _)
  size h := (e.sb_sub _).symm.trans (K.size h)
  top hd _ := by rw [e.sub_top]; exact K.top hd _
  bot hd _ := by rw [e.sub_bot]; exact K.bot hd _
  sup h k := by rw [e.sub_sup]; exact K.sup h k
  inf h k := by rw [e.sub_inf]; exact K.inf h k
  push f h := by rw [e.sub_push,e.arr_eval]; exact K.push _ h
  pull f h := by rw [e.sub_pull,e.arr_eval]; exact K.pull _ h
  cyl {d hd X u p} Y h := by
    change K.Pair hd ((gadget (e.F.seq F) hd).rectangle u ⊤) _
    rw [e.sub_cyl,rect_seq]
    exact K.push _ (K.cyl _ h)
  down_push hc le h := by rw [e.sub_push,e.arr_down]; exact K.down_push hc le h
  down_pull le h := by rw [e.sub_pull,e.arr_down]; exact K.down_pull le h
  tau_graph hd s X := K.pair_graph (by rw [he.central.arr_tau]; exact K.scalar hd s _)
  product {d hd T X Y} f {u v b z} h k l := by
    rw [e.sub_range] at h
    rw [rect_seq] at l
    have a := k.leftCyl (e.F T)
    rw [rect_seq,e.sub_push,(l.eq (K.push _ a)).mpr rfl,
      ← Mor.seq_push,← e.arr_wr,Mor.seq_push]
    exact K.push _ (K.product (e.arr f) h k a)

end OAI.NumberTheory.Langlands.Low.Door
