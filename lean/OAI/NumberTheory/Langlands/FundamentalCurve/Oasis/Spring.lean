module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Fountain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesCanonical
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Oasis

open Filter AG ED ArithmeticIntersections Arith HeightFacts
open Division Section Section.Geo
open scoped Ac Topology

variable [Curve] [OriginData] [LineData] [Division] [Realize] [ClearNight]
attribute [local instance] ClearNight.panes

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {s : ∀ i, Scalar (R i)} {p : Passage U R S}
  {d e : Type} [Fintype d] [Fintype e]


section
omit [Curve] [OriginData] [LineData] [Division] [Realize] [ClearNight]

lemma arrives_dew (p : Passage U R S) (s : ∀ i, Scalar (R i)) (x) :
    p.unit.Arrives p.unit (fun i => s i x) (dew p s x) := rfl

lemma dew_valid (p : Passage U R S) (v : ∀ i, (s i).Valid) :
    (dew p s).Valid where
  add x y := (arrives_dew p s _).unique
    (((arrives_dew p s x).add (arrives_dew p s y)).of_eq (fun i => (v i).add x y))
  mul x y := (arrives_dew p s _).unique
    (((arrives_dew p s x).seq (arrives_dew p s y)).of_eq (fun i => (v i).mul x y))
  one := (arrives_dew p s _).unique
    (p.unit.arrives_aid.of_eq (fun i => (v i).one))

lemma arrives_scalar (s : ∀ i, Scalar (R i)) (x)
    {A : ∀ i, (R i).B} {B : S.B} (b : Bridge p A B) :
    b.Arrives b (fun i => (s i).target.scalar x (A i)) ((dew p s).target.scalar x B) :=
  b.arrives_tLUnit_inv.seq
    (((arrives_dew p s x).tensor b.arrives_aid).seq b.arrives_tLUnit)

end

omit [OriginData] [LineData] [Division] [Realize]

lemma Crossing.elliptic {F : File R d} {A} (a : Crossing p F A)
    (h : ∀ i, Elliptic (s i).target (F i)) :
    Elliptic (dew p s).target A where
  linear x _ hx := (a.arrives hx hx _).unique
    ((arrives_scalar s x (a.bridge hx)).of_eq (fun i => (h i).linear x hx))
  short {X Y Z} {f g} k := by
    have x : vb X := k.left
    have y : vb Y := k.mid
    have z : vb Z := k.right
    rw [← (a.arrives x y f).eq, ← (a.arrives y z g).eq]
    exact (a.bridge x).mor_short (a.bridge y) (a.bridge z)
      (f := fun i => (F i).map f) (g := fun i => (F i).map g)
      (Eventually.of_forall fun i => (h i).short k)

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
