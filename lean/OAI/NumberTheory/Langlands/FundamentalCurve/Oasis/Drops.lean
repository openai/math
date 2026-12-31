module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Fountain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Oasis

open CategoryTheory.Langlands

open Filter AG ED ArithmeticIntersections Arith HeightFacts
open Division Section Section.Geo
open scoped Ac Topology

variable [Curve] [OriginData] [LineData] [Division] [Realize] [ClearNight]
attribute [local instance] ClearNight.panes

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {s : ∀ i, Scalar (R i)} {p : Passage U R S}
  {d e : Type} [Fintype d] [Fintype e]


omit [OriginData] [LineData] [Division] [Realize]

variable {F : File R d} {G : File R e} {H : File R (d ⊕ e)}
    {A : Team S d} {B : Team S e} {C : Team S (d ⊕ e)}
    (a : Crossing p F A) (b : Crossing p G B) (c : Crossing p H C)

local notation "sky" => skyHorizon d e
local notation "westGlass" => Horizon.sun sky C
local notation "eastGlass" => twin (tensorBi S.B) A B

lemma drops (u : ∀ i, Glow (F i) (G i) (H i)) : ∃ v, Glitters a b c u v := by
  classical
  let l {X Y} (x : vb X) (y : vb Y) := c.bridge ((sky).bundle x y)
  let r {X Y} (x : vb X) (y : vb Y) := (a.bridge x).tensor (b.bridge y)
  let h : (westGlass).Rays eastGlass := fun X Y =>
    if t : vb X ∧ vb Y then (l t.1 t.2).morB (r t.1 t.2) (fun i => (u i).hom X Y)
    else 0
  let k : (eastGlass).Rays westGlass := fun X Y =>
    if t : vb X ∧ vb Y then (r t.1 t.2).morB (l t.1 t.2) (fun i => (u i).inv X Y)
    else 0
  have mh {X Y} (x : vb X) (y : vb Y) :
      (l x y).Arrives (r x y) (fun i => (u i).hom X Y) (h X Y) := by
    rw [show h X Y = _ from dite_eq_left (And.intro x y)]
    rfl
  have mk {X Y} (x : vb X) (y : vb Y) :
      (r x y).Arrives (l x y) (fun i => (u i).inv X Y) (k X Y) := by
    rw [show k X Y = _ from dite_eq_left (And.intro x y)]
    rfl
  suffices (westGlass).Uniform eastGlass h k from ⟨⟨h,k,this⟩,fun _ _ => mh⟩
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ?_,?_⟩
  · intro X V Y y x v f
    have i := c.arrives ((sky).bundle x y) ((sky).bundle v y) ((sky).wide.map f (aid Y))
    have j := (a.arrives x v f).tensor (b.bridge y).arrives_aid
    exact (i.seq (mh v y)).unique
      (((mh x y).seq j).of_eq (fun i => (u i).uniform.hom.left y x v f))
  · intro X Y W x y w g
    have i := c.arrives ((sky).bundle x y) ((sky).bundle x w) ((sky).wide.map (aid X) g)
    have j := (a.bridge x).arrives_aid.tensor (b.arrives y w g)
    exact (i.seq (mh x w)).unique
      (((mh x y).seq j).of_eq (fun i => (u i).uniform.hom.right x y w g))
  · intro X V Y y x v f
    have i := c.arrives ((sky).bundle x y) ((sky).bundle v y) ((sky).wide.map f (aid Y))
    have j := (a.arrives x v f).tensor (b.bridge y).arrives_aid
    exact (j.seq (mk v y)).unique
      (((mk x y).seq i).of_eq (fun i => (u i).uniform.inv.left y x v f))
  · intro X Y W x y w g
    have i := c.arrives ((sky).bundle x y) ((sky).bundle x w) ((sky).wide.map (aid X) g)
    have j := (a.bridge x).arrives_aid.tensor (b.arrives y w g)
    exact (j.seq (mk x w)).unique
      (((mk x y).seq i).of_eq (fun i => (u i).uniform.inv.right x y w g))
  · intro X Y x y
    exact ((mh x y).seq (mk x y)).unique
      ((l x y).arrives_aid.of_eq (fun i => (u i).uniform.hom_inv x y))
  · intro X Y x y
    exact ((mk x y).seq (mh x y)).unique
      ((r x y).arrives_aid.of_eq (fun i => (u i).uniform.inv_hom x y))

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
