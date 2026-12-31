module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.TensorScalar

/-! # Scalars through composite extensions and returns -/

public section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.TFun

variable {C D E : Ac} [Tensor C] [Tensor D] [Tensor E]

private theorem id_mapUnit_aux49 (a : Mor (tUnit C) (tUnit C)) :
    (id C).mapUnit a = a := by
  change aid _ ≫ₐ a ≫ₐ aid _ = _
  rw [Mor.seq_aid, Mor.aid_seq]

private theorem seq_mapUnit_aux49 (F : TFun C D) (G : TFun D E) (a : Mor (tUnit C) (tUnit C)) :
    (F.seq G).mapUnit a = G.mapUnit (F.mapUnit a) := by
  change (G.unit.hom ≫ₐ G.map F.unit.hom) ≫ₐ G.map (F.map a) ≫ₐ
    G.map F.unit.inv ≫ₐ G.unit.inv = _
  simp only [mapUnit, AF.map_seq, Mor.seq_assoc]

theorem mapUnit_eq_self_of_back (F : TFun C C) (a : Mor (tUnit C) (tUnit C))
    (b : Mor (F (tUnit C)) (tUnit C))
    (unit : F.unit.hom ≫ₐ b = aid _) (nat : F.map a ≫ₐ b = b ≫ₐ a) :
    F.mapUnit a = a := by
  calc
    _ = F.mapUnit a ≫ₐ F.unit.hom ≫ₐ b := by rw [unit, Mor.seq_aid]
    _ = a := by rw [raₐ% F.mapUnit_unit a, nat, ← Mor.seq_assoc, unit, Mor.aid_seq]

end OAI.NumberTheory.Langlands.TFun

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S T : Arith}

theorem Map.id_c_mapUnit (a : Mor (tUnit R.C) (tUnit R.C)) :
    (id R).cT.mapUnit a = a := TFun.id_mapUnit_aux49 a

theorem TMap.seq_c_mapUnit (f : TMap R S) (g : TMap S T) (a : Mor (tUnit R.C) (tUnit R.C)) :
    (f.seq g).cT.mapUnit a = g.cT.mapUnit (f.cT.mapUnit a) :=
  f.cT.seq_mapUnit_aux49 g.cT a

theorem Map.seq_c_mapUnit (f : Map R S) (g : Map S T) (a : Mor (tUnit R.C) (tUnit R.C)) :
    (f.seq g).cT.mapUnit a = g.cT.mapUnit (f.cT.mapUnit a) :=
  f.cT.seq_mapUnit_aux49 g.cT a

theorem ReturnFilter.back_c_mapUnit {f : Map R S} {θ} (F : ReturnFilter f θ)
    (a : Mor (tUnit R.C) (tUnit R.C)) :
    ∀ᶠ r in F.l, r.cT.mapUnit (f.cT.mapUnit a) = a := by
  filter_upwards [F.unitC, F.naturalC a] with r u n
  rw [← TFun.seq_mapUnit_aux49]
  exact TFun.mapUnit_eq_self_of_back _ a (r.backC _)
    ((Mor.seq_assoc ..).trans u) n

theorem Map.id_g_mapUnit (a : Mor (tUnit R.G) (tUnit R.G)) :
    (id R).gT.mapUnit a = a := TFun.id_mapUnit_aux49 a

theorem TMap.seq_g_mapUnit (f : TMap R S) (g : TMap S T) (a : Mor (tUnit R.G) (tUnit R.G)) :
    (f.seq g).gT.mapUnit a = g.gT.mapUnit (f.gT.mapUnit a) :=
  f.gT.seq_mapUnit_aux49 g.gT a

theorem Map.seq_g_mapUnit (f : Map R S) (g : Map S T) (a : Mor (tUnit R.G) (tUnit R.G)) :
    (f.seq g).gT.mapUnit a = g.gT.mapUnit (f.gT.mapUnit a) :=
  f.gT.seq_mapUnit_aux49 g.gT a

theorem ReturnFilter.back_g_mapUnit {f : Map R S} {θ} (F : ReturnFilter f θ)
    (a : Mor (tUnit R.G) (tUnit R.G)) :
    ∀ᶠ r in F.l, r.gT.mapUnit (f.gT.mapUnit a) = a := by
  filter_upwards [F.unitG, F.naturalG a] with r u n
  rw [← TFun.seq_mapUnit_aux49]
  exact TFun.mapUnit_eq_self_of_back _ a (r.backG _)
    ((Mor.seq_assoc ..).trans u) n

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
