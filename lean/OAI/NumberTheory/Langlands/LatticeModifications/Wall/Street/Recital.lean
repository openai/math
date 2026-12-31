module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Stave.Beats
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Theatre
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Decode
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pane
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic Polygon

variable {c : S.Center} {X : Space R.k} {G : GD X}
    {j : X ⟶ S.atlas 1}

abbrev pit (c : S.Center) := c.profile.castSpace c.a R.k

variable {f : X ⟶ pit c}

abbrev window (c : S.Center) (J : G.Map (S.gd 1) j) (b : c.a.Block) (i : b.val.Edge) :=
  (S.pane c.i (.inl (b.val.edge i)) b.val.factor).pull J



structure Solo (c : S.Center) {A : R.Alg} (a : (S.gd 1).arr A) (s t : Stave c.profile c.a A) : Prop where
  wind (b) :
    (t.brow b).val *
        (S.vertexCoin c.i (b.val.vertex 0) b.val.factor).mat a = (s.brow b).val
  fwd (b : c.a.Block) (i : b.val.Edge) : b.val.forward = true →
    t.beat b i * (S.pane c.i (.inl (b.val.edge i)) b.val.factor).src.mat a = s.beat b i
  rev (b : c.a.Block) (i : b.val.Edge) : b.val.forward = false →
    t.leaf b i.castSucc * (S.pane c.i (.inl (b.val.edge i)) b.val.factor).dst.mat a =
      s.leaf b i.castSucc
  aux (i) :
    (t.x.before (.inr i) ()).val * (S.pane c.i (.inr i) ()).src.mat a =
      (s.x.before (.inr i) ()).val

structure Recital (c : S.Center) (J : G.Map (S.gd 1) j)
    {f : X ⟶ pit c} (_F : G.Map (GD.discrete _) f) where
  part {A : R.Alg} [PerfectRing A R.p] : X A → Stave c.profile c.a A
  decode {A : R.Alg} [PerfectRing A R.p] (x : X A) :
    Decode (part x) (f.app x)
  nat {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p] (φ : A ⟶ B) (x : X A) :
    (part x).map φ.hom.toRingHom = part (X.map φ x)
  solo {A : R.Alg} [PerfectRing A R.p] {x y : X A} {a} :
    G.Edge a x y → Solo c (J.arr.app a) (part x) (part y)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
