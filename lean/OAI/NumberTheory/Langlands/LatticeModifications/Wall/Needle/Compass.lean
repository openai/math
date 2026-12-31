module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerSpire
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerDial

/-!
# Making farm maps for peaks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Crewed
variable {f : Fan S} {O O' : Layer S} {T : Trait S}
    {h : 0 < (O.level:ℕ∞)} {h' : 0 < (O'.level:ℕ∞)}
    {P : Needle O h T f} {Q : Needle O' h' T f} {N : Precision S}

namespace Needle

/-- A geometric map over the base-job layer change. -/
structure Bearing (P : Needle O h T f) (Q : Needle O' h' T f) where
  layer : O.Map O'
  unit : layer.e = 1
  map : P.space ⟶ Q.space
  over : map ≫ Q.base = P.base ≫ f.changeLayer layer


namespace Bearing

variable (q : P.Bearing Q) {A : R.Alg}

lemma fst : q.map ≫ Q.sil.map = P.sil.map ≫ q.layer.map :=
  congrArg (· ≫ prod.fst) q.over

lemma dir : q.map ≫ Q.dir = P.dir :=
  congrArg (· ≫ prod.snd) q.over

lemma fst_app (x : P.space A) :
    Q.sil.map.app (q.map.app x) = q.layer.map.app (P.sil.map.app x) :=
  congrArg (fun f => f.app x) q.fst

lemma dir_app (x : P.space A) : Q.dir.app (q.map.app x) = P.dir.app x :=
  congrArg (fun f => f.app x) q.dir

lemma t (x : P.space A) : Q.sil.t.app (q.map.app x) = P.sil.t.app x := by
  erw [comp_app, q.fst_app, q.layer.t, q.unit, R.ram_one]
  rfl

def descend (a : (f.air T h).arr A) : (f.air T h').arr A :=
  ⟨a.x, a.u.descend q.layer.le, Animator.Okay.descend q.layer.le h' a.fit⟩

lemma comp (a b : (f.air T h).arr A) (e : a.x = b.x) :
    q.descend ((f.air T h).comp a b e) =
      (f.air T h').comp (q.descend a) (q.descend b) e :=
  Current.Arrow.ext rfl <|
    (Animator.Mul.descend q.layer.le h' ((f.air T h).mul a b e)).unique
      ((f.air T h').mul (q.descend a) (q.descend b) e)

def arr : P.farm.gd.arr ⟶ Q.farm.gd.arr where
  app a := ⟨(q.descend a.1.1, q.map.app a.1.2), a.2.trans (q.t _).symm⟩
  naturality _ _ :=
    Subtype.ext <| Prod.ext
      (Current.Arrow.ext rfl (Animator.descend_map ..)) (q.map.naturality ..)

/-- Compatibility after projecting the target to its base. -/
lemma compat (p : P.Spun) (p' : Q.Spun)
    (a : (f.air T h).arr A) (x : P.space A) (e : a.x = P.sil.t.app x) :
    Q.base.app (Q.sil.wind.act (q.descend a) (q.map.app x) (e.trans (q.t _).symm)) =
    Q.base.app (q.map.app (P.sil.wind.act a x e)) := by
  obtain ⟨h₁, -⟩ := p
  obtain ⟨h₂, -⟩ := p'
  apply Prod.ext
  · change Q.sil.map.app _ = Q.sil.map.app _
    erw [q.fst_app, Q.sil.over, P.sil.over, q.layer.lift]
    exact O'.lift_congr rfl rfl (q.fst_app _)
  · change Q.dir.app _ = Q.dir.app _
    erw [q.dir_app, ← h₁, ← h₂, q.dir_app]
    have eq : (f.air T h').steer (q.descend a) = (f.air T h).steer a :=
      Animator.descend_driver q.layer.le h' a.fit
    rw [eq]


def Fits : Prop :=
  q.arr ≫ Q.farm.gd.tgt = P.farm.gd.tgt ≫ q.map

lemma fits [ChartedAPI R.k] [TerrainAPI S] [LandAPI S] [VistaAPI S]
    [LoftAPI S] [LiftAPI R.toGround] [ClimateAPI S]
    (p : P.Spun) (p' : Q.Spun) (s : P.Sound N) (s' : Q.Sound N) : q.Fits := by
  have c := (LoftAPI.climate s).arrow
  refine s'.noble.unique (f.base_clean s'.layer) c.toClean ?_ ?_ rfl
  · apply Job.away_of_t
    refine Eq.trans ?_ c.t
    exact hom_ext fun _ _ => q.t _
  · exact hom_ext fun _ a => q.compat p p' _ _ a.2

def sp : P.sil.sp ⟶ Q.sil.sp where
  app x := ⟨q.map.app x.1, (q.t _).trans x.2⟩
  naturality _ _ := Subtype.ext (q.map.naturality ..)

variable {q} (e : q.Fits)
include e

def gdMap : P.farm.gd.Map Q.farm.gd q.map where
  arr := q.arr
  src _ := rfl
  tgt a := congrArg (fun f => f.app a) e
  comp a b h := by
    refine Subtype.ext (Prod.ext (q.comp _ _ ?_) rfl)
    exact a.2.trans (((P.farm.invariant _).symm.trans (congrArg _ h)).trans b.2.symm)

def special : Special.Map q.layer P.sil.special Q.sil.special where
  map := q.sp
  over := hom_ext fun _ _ => Subtype.ext (q.fst_app _)
  equivariant := {
    le := q.layer.le
    inputs := fun _ => rfl
    action := fun a x ha => Subtype.ext
      (((gdMap e).tgt (P.sil.castSp.app ⟨x, a, ha⟩)).symm)
  }

def Fits.farmMap : P.farm.Map Q.farm where
  layer := q.layer
  map := q.map
  t x := by erw [q.unit, R.ram_one]; exact q.t x
  gdMap := gdMap e
  special := special e
  comm := rfl
  comm_arr := rfl

end Bearing

/-- Forgetful map over one layer. -/
structure Gangway (P : Needle O h T f) (M : Model O T) where
  map : P.space ⟶ M.space
  over : map ≫ M.map = P.sil.map

namespace Gangway

variable {M : Model O T} (q : P.Gangway M) {A : R.Alg}

lemma app (x : P.space A) : M.map.app (q.map.app x) = P.sil.map.app x :=
  congrArg (fun f => f.app x) q.over

def arr : P.farm.gd.arr ⟶ M.gd.arr where
  app a := ⟨q.map.app a.1.2, a.1.1.u.a, by
    rw [← M.equivariant.inputs, q.app]
    change Actor.Fits _ (T.input.app (P.sil.t.app _))
    rw [← a.2]
    exact a.1.1.fit.1⟩
  naturality _ _ := Reframe.Arrow.ext (q.map.naturality ..) rfl

lemma compat (a : P.farm.gd.arr A) :
    M.map.app (M.gd.tgt.app (q.arr.app a)) = P.sil.map.app (P.farm.gd.tgt.app a) := by
  change M.map.app (M.act.act a.1.1.u.a _ _) =
    P.sil.map.app (P.sil.wind.act a.1.1 a.1.2 a.2)
  erw [P.sil.over, M.equivariant.act]
  refine O.lift_congr ?_ rfl (q.app _)
  exact congrArg T.input.app ((congrArg O.t.app (q.app _)).trans a.2.symm)

def Fits : Prop :=
  q.arr ≫ M.gd.tgt = P.farm.gd.tgt ≫ q.map

lemma fits [AirAPI S] [LiftAPI R.toGround] [ClimateAPI S] [LoftAPI S]
    (s : P.Sound N) (m : M.Nice) : q.Fits := by
  have c := (LoftAPI.climate s).arrow
  refine m.noble.unique (s.layer.fleet_ready T N).toClean c.toClean
    (f := P.farm.gd.tgt ≫ P.sil.map)
    (Job.away_of_t _ _ _ c.t)
    (hom_ext fun _ a => q.compat a)
    (hom_ext fun _ _ => q.app _)

def sp : P.sil.sp ⟶ M.special.space where
  app x := ⟨(q.map.app x.1, P.sil.spMap.app x), q.app _⟩
  naturality _ _ := Subtype.ext (Prod.ext (q.map.naturality ..) (P.sil.spMap.naturality ..))

variable {q} (e : q.Fits)
include e

def gdMap : P.farm.gd.Map M.gd q.map where
  arr := q.arr
  src _ := rfl
  tgt a := congrArg (fun f => f.app a) e
  comp a b H := by
    have e' := a.2.trans (((P.farm.invariant _).symm.trans (congrArg _ H)).trans b.2.symm)
    exact Reframe.Arrow.ext rfl ((f.air T h).mul _ _ e').a

def special : Special.Map (.refl O) P.sil.special M.special where
  map := q.sp
  over := rfl
  equivariant := Reframe.equivariant_mk (fun _ => rfl) fun a x ha =>
    Subtype.ext <| Prod.ext
      ((((gdMap e).tgt (P.sil.castSp.app ⟨x, a, ha⟩)).symm).trans
        (M.equivariant_spIncl.act a (q.sp.app x) ha).symm)
      ((P.sil.special.equivariant.act a x ha).trans
        (M.special.equivariant.act a (q.sp.app x) ha).symm)

def Fits.farmMap : P.farm.Map M.farm where
  layer := .refl O
  map := q.map
  t x := (congrArg _ (q.app x)).trans (R.ram_one _).symm
  gdMap := gdMap e
  special := special e
  comm := rfl
  comm_arr := hom_ext fun _ _ => Reframe.Arrow.ext rfl
    ((Actor.lower_refl _).trans (Actor.lower_refl _))

end Gangway
end Needle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
