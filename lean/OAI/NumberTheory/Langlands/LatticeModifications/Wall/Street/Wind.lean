module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Recital
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Melody

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic Polygon

variable {c : S.Center} {X : Space R.k} {G : GD X}
    {j : X ⟶ S.atlas 1}
    {J : G.Map (S.gd 1) j} {f : X ⟶ pit c} {F : G.Map (GD.discrete _) f}

private lemma constant (S : Shape R) (i : R.I) (e) (v : (S.profile i).Vertex) :
    (S.vertexCoin i v e).line.cls = (S.vertexCoin i 0 e).line.cls := by
  induction v using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [vertexCoin_succ, GD.Pane.cls_dst_eq_src]
    exact ((S.srcLift i (.inl k) e).cls_eq (fun _ _ => S.unit_srcLift ..)).trans ih

namespace Recital
variable [ChartedAPI R.k] (d : Recital c J F)
    (cx : Charted X) (ca : Charted G.arr)
include d cx ca

lemma wind (b : c.a.Block) :
    EPic.pull J (S.vertexCoin c.i (b.val.vertex 0) b.val.factor).line.cls = 0 := by
  let z := (S.vertexCoin c.i (b.val.vertex 0) b.val.factor).pull J
  refine Melody.cls (p := R.p) (c := z.det) (L := .one G)
    ⟨fun x => (d.part x |>.brow b).val.det, ?_, ?_, ?_⟩ cx ca
  · intro A B _ _ φ x y e
    subst y
    rw [← d.nat]
    exact φ.hom.toRingHom.map_det _
  · intro A _ x y a h
    change (d.part x |>.brow b).val.det =
      (z.mat a).det * (d.part y |>.brow b).val.det
    rw [← (d.solo h).wind,Matrix.det_mul,mul_comm]; rfl
  · intro A _ x v
    exact (IsUnit.isUnit_iff_mulRight_bijective.mp
      ((d.part x |>.brow b).isUnit.map Matrix.detMonoidHom)).surjective v

lemma wind_low (b : c.a.Block) (i : b.val.Edge) :
    (window c J b i).low.line.cls = -(window c J b i).high.line.cls := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, ← GD.Pane.cls_dst]
  change EPic.pull J (S.vertexCoin c.i (b.val.edge i).succ b.val.factor).line.cls = 0
  rw [constant, ← constant _ _ _ (b.val.vertex 0)]
  exact d.wind cx ca _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Recital
