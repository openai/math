module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelNormalization.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Chart orientation on a chain panel -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt chain

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type}
    {X Y : Space k}

structure PanelSlice (s : Step n E)
    {f : X ⟶ latSpace p k n E}
    (z : Y ⟶ AffSpace X s.UpperIdx) (i : Y ⟶ pb (src p k [s]) f) where
  over : z ≫ AffSpace.π .. = i ≫ pb.snd ..
  pe : PerfectEquiv p z
  g {A : CommAlgCat.{0} k} [PerfectRing A p] : X A → Gauge n E (Ghost p A)
  natural {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : X A) :
    g (X.map φ x) = Gauge.map (Ghost.map φ.hom.toRingHom) (g x)
  base {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    f.app x = (Lats.ofFrame (g x)).pt
  target {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) :
    (i.app y).val.1.tgt =
      (Lats.ofFrame (g (z.app y).1 *
        Gauge.map (algebraMap (WittVector p A) _)
          (s.upper (fun i => WittVector.teichmuller p ((z.app y).2 i))) *
        s.diag (Lat.power p A 1))).pt

variable (p k n E) [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]

class PanelSliceLaw : Prop where
  chart {s : Step n E} {X Y : Space k}
      [Zariski X] [PerfectLocal p X] [Zariski Y] [PerfectLocal p Y]
      {f : X ⟶ latSpace p k n E}
      {z : Y ⟶ AffSpace X s.UpperIdx} {i : Y ⟶ pb (src p k [s]) f}
      (h : PanelSlice s z i) :
    OpenImm i ∧
    (((ChainOrientation.step s).base (pb.isPullback _ f)).thenAs
      (flatOp i) rfl).post z h.over = flatOp _

end OAI.NumberTheory.Langlands.LatticeModifications

