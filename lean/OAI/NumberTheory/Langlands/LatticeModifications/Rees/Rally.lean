module

public import OAI.NumberTheory.Langlands.DG.DGCat.Biprod
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rack
public import OAI.NumberTheory.Langlands.PriceDefs

/-!
# Rees rally setting

Only the deformation-comparison data at fixed rack. We permit
partitions (particular coefficient maps) without locking to concrete BUP;
the application will use BUP to build the required cone explicitly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open DG _root_.CategoryTheory Limits

/-- Positive target (often metal heart property). -/
structure Turf where
  D : DGCat.{0}
  [stable : Stable D]
  ok : D.Obj → Prop

attribute [instance] Turf.stable

def Turf.Sound (c : Turf) : Prop :=
  ∀ X Y, c.ok X → c.ok Y → c.D.NoNeg X Y

def Cooks {a b : Turf} (F : Enh a.D b.D) : Prop :=
  ∀ X, a.ok X → b.ok (F.ob X)

/-- Coefficient change setting for one deformation limit.

`src` base coefficients; `part` are path coefficients; `pre` typically bounded
families on the coordinate coefficients; `dst` receives their limit.
We take path coefficients constant (use same part ultraproduct for each year).
All positive-value matchings use these maps. -/
structure Rally (src dst : Turf) where
  part : Turf
  pre : Turf
  I : Type
  route : Filter I
  stair : Enh src.D part.D
  spot (i : I) : Enh pre.D part.D
  top : Enh pre.D dst.D

variable {src dst : Turf} (e : Rally src dst)

/-- Along a rally we will need different numerical assessments.
The minimal one is any testing price on path coefficients, only for
reflection of positive acyclicity. -/
structure Rally.Sound : Prop where
  src_pos : src.Sound
  dst_pos : dst.Sound
  part_pos : e.part.Sound
  pre_pos : e.pre.Sound
  stair : Cooks e.stair
  spot (i : e.I) : Cooks (e.spot i)
  top : Cooks e.top
  ne : e.route.NeBot
  test {U : e.pre.D.Obj} : (∀ i, IsZero ((e.spot i).ob U)) → IsZero U
  toll : ∃ P : Price e.part.D.triCat, ∀ U V, IsZero (e.top.ob V) →
    (∀ i p, P.r p (e.stair.ob U) ≤ P.r p ((e.spot i).ob V)) → IsZero U

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
  (r : Rack S)

/-- Net criterion for one deformation step. Pointwise short exactness. -/
def Bounce {I : Type} [SmallCategory I] {D : DGCat.{0}} [Stable D]
    (f g l : I ⥤ D.Obj) : Prop :=
  ∃ (a : g ⟶ f) (b : g ⟶ l) (c : f ⟶ l) (d : l ⟶ l), ∀ x,
    D.triCat.tri (biprod.lift (a.app x) (b.app x)) (biprod.desc (c.app x) (d.app x))

/-- Path-goer condition for a family of raw diagrams.
All intermediates positive multi-additive. No "strictly smaller" or order condition:
any member may be the cancelling term. Isomorphism steps are allowed. -/
def Rally.Path {J : Type} (f : J → r.trip ⥤ src.D.Obj) :
    (r.trip ⥤ e.part.D.Obj) → (r.trip ⥤ e.part.D.Obj) → Prop :=
  Relation.ReflTransGen fun g g' =>
    (∀ x, e.part.ok (g'.obj x)) ∧ Trip.Multi g' ∧
      (Nonempty (g ≅ g') ∨ ∃ j, Bounce g g' (f j ⋙ e.stair.h))

/-- All deformation hypotheses (apart from soundness and domain validity). -/
structure Rally.Team {J : Type} (f : J → r.trip ⥤ src.D.Obj) (g : J → r.Pack dst.D) : Prop where
  pos (j : J) (x) : src.ok ((f j).obj x)
  multi (j : J) : Trip.Multi (f j)
  reach (j : J) : ∃ last : r.trip ⥤ e.pre.D.Obj,
    (∀ x, e.pre.ok (last.obj x)) ∧ Trip.Multi last ∧
    Nonempty (last ⋙ e.top.h ≅ (r.glance _).obj (g j)) ∧
    ∀ i, e.Path r f (f j ⋙ e.stair.h) (last ⋙ (e.spot i).h)

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
