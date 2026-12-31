module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.VDivReal

import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer

/-!
# Fiber products of special stages

Transport and pulling to a common stage.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open Langlands

open Langlands.AG _root_.CategoryTheory Space
variable {R : Roster} {S : Shape R} {O P Q : Layer S}

variable {f : P.Map O} {g : Q.Map P} {X : Special O} {Y : Special P}

abbrev collect (a : Special.Map f Y X) :=
  EPicR.pull a.gdMap

lemma collect_trans {Z : Special Q} (b : Special.Map g Z Y)
    (a : Special.Map f Y X) (L) :
    collect (b.trans a) L = collect b (collect a L) := by
  unfold collect
  rw [Special.Map.gd_trans]
  exact EPicR.pull_comp _ _ _

lemma collect_congr {f' : P.Map O} (a : Special.Map f Y X)
    (a' : Special.Map f' Y X) (e : a.map = a'.map) :
    collect a = collect a' :=
  pull_eq_of_arr e (a.equivariant.gd_congr _ e)

variable {Z : Special O} (a : Special.Map (.refl O) Z X)

def over : Stage X.act := ⟨_, a.map, _, Z.act, a.equivariant⟩

lemma comm : a.map ≫ X.map = Z.map := a.over

open Reframe Shape

lemma cart : a.gdMap.Cart := by
  refine isPullback_of_app a.gdMap.square_src ?_ ?_
  · intro A x y ex ey
    refine Arrow.ext ey ?_
    have eq : Actor.lower a.equivariant.le x.actor = Actor.lower a.equivariant.le y.actor :=
      congrArg Arrow.actor ex
    rwa [Actor.lower_refl, Actor.lower_refl] at eq
  · intro A x y e
    change x.src = a.map.app y at e
    refine ⟨⟨y,x.actor,?_⟩, Arrow.ext e.symm (Actor.lower_refl _), rfl⟩
    rw [← a.equivariant.inputs, ← e]
    exact x.fits

variable (b : Special.Map f Y X)

def cross : Special P :=
  Y.comp ((over a).pull b.equivariant)

def east : Special.Map (.refl P) (cross a b) Y where
  map := ((over a).pull b.equivariant).map
  over := rfl
  equivariant := ((over a).pull b.equivariant).equivariant

def west : Special.Map f (cross a b) Z where
  map := (over a).pullMap b.equivariant
  over := by
    rw [← comm a]
    change (over a).pullMap b.equivariant ≫ ((over a).map ≫ X.map) =
      (((over a).pull b.equivariant).map ≫ Y.map) ≫ f.sp
    rw [← Category.assoc, Stage.pull_comm, Category.assoc, b.over]
    rfl
  equivariant := (over a).pull_equivariant b.equivariant

lemma square :
    IsPullback (west a b).map (east a b).map a.map b.map :=
  pb.isPullback ..

lemma cross_class (L) :
    collect (west a b) (collect a L) = collect (east a b) (collect b L) := by
  rw [← collect_trans, ← collect_trans]
  exact DFunLike.congr_fun (collect_congr _ _ (square a b).w) _


lemma east_range :
    Set.range (ptMap (east a b).map) = ptMap b.map ⁻¹' Set.range (ptMap a.map) :=
  (square a b).flip.range_ptMap

variable [ChartedAPI R.k]

lemma factor_proper {E F G : Space R.k} {i : E ⟶ F} {j : F ⟶ G} {k : E ⟶ G}
    (hE : Charted E) (hF : Charted F) (hG : Charted G)
    (pj : PQPProper j) (pk : PQPProper k) (e : i ≫ j = k) :
    PQPProper i :=
  (PQPProper.of_closedImm hE (hE.pb hF hG k j)
    (pj.separated.graph e.symm)).comp (pk.base (pb.isPullback ..))

lemma proper (hO : Charted O.sp) (hZ : Z.Valid) (hX : X.Valid) :
    PQPProper a.map :=
  factor_proper hZ.charted hX.charted hO hX.proper hZ.proper (comm a)

lemma valid_cross (hO : Charted O.sp) (hZ : Z.Valid) (hY : Y.Valid) (hX : X.Valid) :
    (cross a b).Valid :=
  ⟨hY.layer, hZ.charted.pullback hY.charted hX.charted (square a b),
    ((proper a hO hZ hX).base (square a b)).comp hY.proper⟩

lemma valid_venue (f : P.Map O) (hP : P.Valid) (vP : Charted P.sp) (vO : Charted O.sp)
    (hX : X.Valid) : (venue f X).Valid :=
  ⟨hP,hX.charted.pb vP vO .., hX.proper.base (pb.isPullback ..)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
