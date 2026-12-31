module

public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Abstract interface to axes products

Paper 2 product systems. Here all that is needed as input to specify
the product property is a right action on a wire system S. In application
this is the maximal completed unary horizontal system.

A valid Family consists of wire systems D J, one per finite axis set J, each
with a copy of S for every axis. Roughly, these copies generate up to attainment,
and intersect cuts with rank given by an infimum over translates. Also included
are reindexings and product actions.

For convenience there is a standard choice `a.products`, defined even absent
any hypotheses; to use it one proves existence of any valid family.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {G : Type} [Group G]

/-- Product data for finite axis sets. -/
structure Family (a : S.RightAct G) where
  D (J : Type) [Finite J] : WireSys C
  axis {J : Type} [Finite J] (j : J) : S.Emb (D J)
  reindex {I J : Type} [Finite I] [Finite J] (f : I ↪ J) : (D I).Emb (D J)
  action (J : Type) [Finite J] : (D J).RightAct (J → G)
  reindex_refl (J : Type) [Finite J] : reindex (.refl J) = .id _
  reindex_trans {I J K : Type} [Finite I] [Finite J] [Finite K] (f : I ↪ J) (g : J ↪ K) :
    reindex (f.trans g) = (reindex g).comp (reindex f)
  reindex_axis {I J : Type} [Finite I] [Finite J] (f : I ↪ J) (i : I) {X} (p : S.pred X) :
    reindex f (axis i p) = axis (f i) p
  act_reindex {I J : Type} [Finite I] [Finite J] (f : I ↪ J) (g : J → G)
      {X} (p : (D I).pred X) :
    (action J).act g (reindex f p) = reindex f ((action I).act (g ∘ f) p)

namespace Family

variable {a : S.RightAct G} (P : a.Family) {J : Type} [Finite J]

attribute [simp] reindex_refl reindex_axis

/-- Restrict which subsystem of each axis is used. -/
def sub (U : J → S.Sub) : (P.D J).Sub :=
  (⨆ j, (P.axis j).image (U j)).attain

/-- Valid product family. No uniqueness is imposed on the type, only the laws. -/
class Valid : Prop where
  attained (J : Type) [Finite J] : (P.D J).Attained
  generated (J : Type) [Finite J] : (⨆ j : J, (P.axis j).range).attain = ⊤
  act_axis {J : Type} [Finite J] (g : J → G) (j : J) {X} (p : S.pred X) :
    (P.action J).act g (P.axis j p) = P.axis j (a.act (g j) p)
  independent (J : Type) [Finite J] : (P.D J).Independent
  rank_law {J : Type} [Finite J] (s : Finset J) {X} (p : J → S.pred X) :
    IsGLB (Set.range fun g : J → G => rk (s.inf fun j => a.act (g j) (p j)))
      (rk (s.inf fun j => P.axis j (p j)))

attribute [instance] Valid.attained Valid.independent

theorem act_axis [P.Valid] (g : J → G) (j : J) {X} (p : S.pred X) :
    (P.action J).act g (P.axis j p) = P.axis j (a.act (g j) p) :=
  Valid.act_axis g j p

theorem generated [P.Valid] (J : Type) [Finite J] :
    (⨆ j : J, (P.axis j).range).attain = ⊤ :=
  Valid.generated J

theorem rank_law [P.Valid] (s : Finset J) {X} (p : J → S.pred X) :
    IsGLB (Set.range fun g : J → G => rk (s.inf fun j => a.act (g j) (p j)))
      (rk (s.inf fun j => P.axis j (p j))) :=
  Valid.rank_law s p

instance : Nonempty a.Family :=
  ⟨{ D := fun _ _ => S
     axis := fun _ => .id S
     reindex := fun _ => .id S
     action := fun _ _ =>
       { act := fun _ => .id S
         act_one := rfl
         act_mul := fun _ _ => rfl }
     reindex_refl := fun _ _ => rfl
     reindex_trans := fun _ _ => rfl
     reindex_axis := fun _ _ _ _ => rfl
     act_reindex := fun _ _ _ _ => rfl }⟩

end Family

/-- Standard choice of product family (valid if a valid one exists). -/
def products (a : S.RightAct G) : a.Family :=
  Classical.epsilon Family.Valid

theorem products_valid (a : S.RightAct G) (h : ∃ P : a.Family, P.Valid) :
    a.products.Valid :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Langlands.WireSys.RightAct
