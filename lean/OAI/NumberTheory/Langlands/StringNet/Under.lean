module

public import OAI.NumberTheory.Langlands.StringNet.Cert
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Certifying under functors

Object/scoping wrappers around `Cert` so that we can directly recurse over
expressions containing (nested) tensor functors and their structural maps.
The root scope has functor `TFun.id`. Used for proof generation.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.StringNet

open scoped Ac

universe u v w

variable {C : Ac.{u}} [Tensor C] {D : Ac.{v}} [Tensor D]
variable (S : TFun D C)

/-- Bind to the image of an object. -/
structure Slot (x : D) where
  bind : Bind (S x)

@[expose] def Slot.leaf (x : D) (n : ℕ) : Slot S x := ⟨.leaf _ n⟩

@[expose] def Slot.one : Slot S (tUnit D) := ⟨.via .one S.unit⟩

@[expose] def Slot.pair {x y : D} (X : Slot S x) (Y : Slot S y) : Slot S (x ⊗ₒ y) :=
  ⟨.via (.pair X.bind Y.bind) (S.mul _ _)⟩

variable {E : Ac.{w}} [Tensor E] (F : TFun E D)

@[expose] def Slot.map {x : E} (X : Slot (F.seq S) x) : Slot S (F x) :=
  ⟨X.bind⟩

def Seg {x : D} (X : Slot S x) (i j : ℕ) : Prop := Segment i j X.bind

theorem Seg.leaf (x : D) (i : ℕ) : Seg S (Slot.leaf S x i) i i.succ :=
  Segment.leaf _ _

theorem Seg.one (i : ℕ) : Seg S (Slot.one S) i i :=
  (Segment.one i).via _

theorem Seg.pair {x y : D} (X : Slot S x) (Y : Slot S y) (i j k : ℕ)
    (p : Seg S X i j) (q : Seg S Y j k) :
    Seg S (Slot.pair S X Y) i k :=
  (Segment.pair p q).via _

theorem Seg.map {x : E} (X : Slot (F.seq S) x) (i j : ℕ) (p : Seg (F.seq S) X i j) :
    Seg S (Slot.map S F X) i j := p

def cell {x y : D} (X : Slot S x) (Y : Slot S y) (f : Mor x y) : Gate C :=
  box X.bind Y.bind (S.map f)

theorem Clean.addCell {x y : D} (X : Slot S x) (Y : Slot S y) (f : Mor x y)
    (i j : ℕ) (l : List (Gate C)) (p : Seg S Y i j) (q : Clean j l) :
    Clean i (cell S X Y f :: l) :=
  Clean.cons _ _ p q

/-- Certificate for a scoped arrow. -/
def Run {x y : D} (X : Slot S x) (Y : Slot S y) (f : Mor x y) (l m : List (Gate C)) : Prop :=
  Cert l m X.bind Y.bind (S.map f)

namespace Run

theorem id {x : D} (X : Slot S x) (l : List (Gate C)) : Run S X X (aid _) l l := by
  rw [Run, S.map_aid]
  exact Cert.id ..

theorem seq {x y z : D} (X : Slot S x) (Y : Slot S y) (Z : Slot S z)
    (f : Mor x y) (g : Mor y z) (l m n : List (Gate C))
    (p : Run S X Y f l m) (q : Run S Y Z g m n) :
    Run S X Z (f ≫ₐ g) l n := by
  rw [Run, S.map_seq]
  exact Cert.seq p q

theorem gate {x y : D} (X : Slot S x) (Y : Slot S y)
    (f : Mor x y) (l : List (Gate C)) :
    Run S X Y f (cell S X Y f :: l) l :=
  Cert.gate ..

theorem tensor {x y z w : D} (X : Slot S x) (Y : Slot S y) (Z : Slot S z) (W : Slot S w)
    (f : Mor x y) (g : Mor z w) (l m n : List (Gate C))
    (p : Run S X Y f l m) (q : Run S Z W g m n) :
    Run S (Slot.pair S X Z) (Slot.pair S Y W) (f ⊗ₐ g) l n :=
  (Cert.tensor p q).conjugate (.via _ (S.mul x z)) (.via _ (S.mul y w)) (S.mul_nat f g)

theorem map {x y : E} (X : Slot (F.seq S) x) (Y : Slot (F.seq S) y)
    (f : Mor x y) (l m : List (Gate C))
    (p : Run (F.seq S) X Y f l m) :
    Run S (Slot.map S F X) (Slot.map S F Y) (F.map f) l m := p

theorem finish {x y : C} (X : Slot (.id C) x) (Y : Slot (.id C) y)
    (f g : Mor x y) (l m : List (Gate C)) (j : ℕ)
    (p : Run _ X Y f l []) (q : Run _ X Y g m []) (h : l.Perm m)
    (s : Seg _ X 0 j) (t : Clean j l) : f = g :=
  Cert.finish p q h s t

end Run

/-- Scoped structural change. -/
def Rule {x y : D} (X : Slot S x) (Y : Slot S y) (a : IsoA x y) : Prop :=
  Rel X.bind Y.bind (S.iso a)

namespace Rule

theorem hom {x y : D} (X : Slot S x) (Y : Slot S y) (a : IsoA x y)
    (p : Rule S X Y a) (l : List (Gate C)) : Run S X Y a.hom l l :=
  Rel.cert p l

theorem inv {x y : D} (X : Slot S x) (Y : Slot S y) (a : IsoA x y)
    (p : Rule S X Y a) (l : List (Gate C)) : Run S Y X a.inv l l :=
  Rel.invCert p l

private theorem pmul {x y : D} (X : Slot S x) (Y : Slot S y) :
    Rel (.pair X.bind Y.bind) (Slot.pair S X Y).bind (S.mul x y) :=
  .via ..

private theorem punit : Rel .one (Slot.one S).bind S.unit :=
  .via ..

theorem braid {x y : D} (X : Slot S x) (Y : Slot S y) :
    Rule S (Slot.pair S X Y) (Slot.pair S Y X) (tBraid x y) :=
  (Rel.braid _ _).conjugate (pmul S X Y) (pmul S Y X) (S.braid x y).symm

theorem assoc {x y z : D} (X : Slot S x) (Y : Slot S y) (Z : Slot S z) :
    Rule S (Slot.pair S (Slot.pair S X Y) Z) (Slot.pair S X (Slot.pair S Y Z))
      (tAssoc x y z) :=
  (Rel.assoc _ _ _).conjugate
    (((pmul S X Y).tensor (.refl Z.bind)).trans (pmul S _ Z))
    (((Rel.refl X.bind).tensor (pmul S Y Z)).trans (pmul S X _)) <| by
      rw [IsoA.trans_hom, IsoA.trans_hom, Mor.seq_assoc]
      exact (S.assoc x y z).symm

theorem lunit {x : D} (X : Slot S x) :
    Rule S (Slot.pair S (.one S) X) X (tLUnit x) :=
  (Rel.lunit _).conjugate
    (((punit S).tensor (.refl X.bind)).trans (pmul S _ X))
    (.refl X.bind) <| by
      rw [IsoA.trans_hom, Mor.seq_assoc, IsoA.refl_hom, Mor.seq_aid]
      exact (S.lunit x).symm

theorem runit {x : D} (X : Slot S x) :
    Rule S (Slot.pair S X (.one S)) X (tRUnit x) :=
  (Rel.runit _).conjugate
    (((Rel.refl X.bind).tensor (punit S)).trans (pmul S X _))
    (.refl X.bind) <| by
      rw [IsoA.trans_hom, Mor.seq_assoc, IsoA.refl_hom, Mor.seq_aid]
      exact (S.runit x).symm

theorem mul {x y : E} (X : Slot (F.seq S) x) (Y : Slot (F.seq S) y) :
    Rule S (Slot.pair S (.map S F X) (.map S F Y))
      (Slot.map S F (.pair _ X Y)) (F.mul x y) :=
  ((pmul S (.map S F X) (.map S F Y)).symm.trans (pmul _ X Y)).rel_of_hom <|
    (S.mul _ _).inv_hom_seq _

theorem unit :
    Rule S (.one S) (Slot.map S F (.one _)) F.unit :=
  ((punit S).symm.trans (punit (F.seq S))).rel_of_hom <|
    S.unit.inv_hom_seq _

end Rule
end OAI.NumberTheory.Langlands.StringNet
