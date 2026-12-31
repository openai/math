module

public import OAI.NumberTheory.Langlands.MapWire
public import OAI.NumberTheory.Langlands.OpSb
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Passing a map on cuts to opposite
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

open scoped Ac

universe u

variable {N C D : Ac.{u}} [Abel C] [Abel C.op] [Abel D] [Abel D.op]
  {F : AF N C} {G : AF N D}
  (e : F.pp.Hom G.pp)

def onOpposite : F.op.pp.Hom G.op.pp where
  app {X} s := (e.wireSb (Sb.unop (U := F.op X) s)).op
  app_top {_} := by erw [Sb.unop_top, wireSb_bot]; exact Sb.op_bot _
  app_bot {_} := by erw [Sb.unop_bot, wireSb_top]; exact Sb.op_top _
  app_sup _ _ := by erw [Sb.unop_sup, wireSb_inf]; exact Sb.op_inf ..
  app_inf _ _ := by erw [Sb.unop_inf, wireSb_sup]; exact Sb.op_sup ..
  app_map f s := by
    erw [Sb.unop_push]
    exact (congrArg Sb.op (e.wireSb_map_pull f.unop _)).trans (Sb.op_pull ..)
  app_pre f s := by
    erw [Sb.unop_pull]
    exact (congrArg Sb.op (e.wireSb_map_push f.unop _)).trans (Sb.op_push ..)

omit [Abel C.op] [Abel D.op] in
private theorem neg {X Y : N} (f g : Mor (F X) (F Y)) :
    e.mapWire (f - g) = e.mapWire f - e.mapWire g := by
  rw [eq_sub_iff_add_eq, ← mapWire_add, sub_add_cancel]

theorem onOpposite_mapWire {X Y : N.op} (f : Mor (F.op X) (F.op Y)) :
    e.onOpposite.mapWire f = (e.mapWire f.unop).op := by
  apply G.op.graphSb_le_graphSb.mp
  rw [← wireSb_graph]
  refine le_of_eq (Sb.unop_inj.mp ?_)
  change ((e.wireSb _).op).unop = _
  erw [Sb.unop_op, AF.graphSb_as_ker, AF.graphSb_as_ker, Sb.unop_ker, Sb.unop_ker]
  let i : Mor X.unop (bip X Y).unop := bip.fst.unop
  let j : Mor Y.unop (bip X Y).unop := bip.snd.unop
  let u : Mor (F Y.unop) (F X.unop) := f.unop
  change e.wireSb ((u ≫ₐ F.map i) - F.map j).range =
    ((e.mapWire u ≫ₐ G.map i) - G.map j).range
  rw [← Mor.push_top, wireSb_push, wireSb_top, neg, mapWire_seq, mapWire_map,
    mapWire_map, Mor.push_top]

end OAI.NumberTheory.Langlands.RawPP.Hom
