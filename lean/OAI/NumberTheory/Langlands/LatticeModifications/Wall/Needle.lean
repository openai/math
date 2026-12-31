module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polarized
public import OAI.NumberTheory.Langlands.AG.RowsAPI

/-!
# Needles

A stage for sampling at a contact peak.
The stage lies over a weighted projective bundle and carries an animator
action compatible on homogeneous coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Shape
variable {R : Roster} {S : Shape R}

namespace Eiger
section
variable {k : Type} [CommRing k]
variable {X : Space k}

/-- Linearization of a line. -/
structure Thread (G : GD X) (L : QC.Line X) where
  act {A} {x y : X A} {a} (h : G.Edge a x y) :
    L.sheaf.obj x →ₗ[A] L.sheaf.obj y
  bij {A} {x y : X A} {a} (h : G.Edge a x y) : Function.Bijective (act h)
  comp {A} {x y z : X A} {a b c} (h : G.Edge a x y) (i : G.Edge b y z) (j : G.Edge c x z)
      (e : G.comp a b (h.link i) = c) (v : L.sheaf.obj x) : act i (act h v) = act j v
  natural {A B} {x y : X A} {x' y' : X B} {a a'} (φ : A ⟶ B)
      (h : G.Edge a x y) (h' : G.Edge a' x' y')
      (hx : X.map φ x = x') (hy : X.map φ y = y') (e : G.arr.map φ a = a')
      (v : L.sheaf.obj x) : L.sheaf.map φ hy (act h v) = act h' (L.sheaf.map φ hx v)

variable {G : GD X} {L : QC.Line X}

@[instance_reducible]
def Thread.line (t : Thread G L) : ELine G where
  sheaf := ⟨L.sheaf,t.act,t.bij,t.comp,t.natural⟩
  isLine := L.isLine

def Thread.Fixes (t : Thread G L) (s : L.sheaf.Sec) : Prop :=
  ∀ {A} {x y : X A} {a} (h : G.Edge a x y), t.act h (s.eval x) = s.eval y

end
end Eiger

/-- Raw stage data. -/
structure Needle (O : Layer S) (hl : 0 < (O.level:ℕ∞)) (T : Trait S) (f : Fan S) where
  sil : Silo O (f.air T hl)
  dir : sil.space ⟶ f.land
  hor : Eiger.Thread sil.gd (f.line.pull dir)

namespace Fan

open scoped Matrix

/-- Vector update `(U,v) ↦ (U,M v + d r U^b)`. -/
def whip (f : Fan S) {l : ℕ∞} (hl : 0 < l) {A : R.Alg}
    (d : R.Coord A) (a : S.Animator l A) (z : S.LandVec A) : S.LandVec A :=
  let p := (core.proj R.p A).hom.toRingHom
  landVec z.u fun j =>
    (p.mapMatrix (a.mat hl d j)) *ᵥ landCoord z j +
      (p d * z.u ^ (f.b j:ℕ)) • (fun i => p (a.r j i))

end Fan

namespace Needle
variable {O : Layer S} {hl : 0 < (O.level:ℕ∞)} {T : Trait S} {f : Fan S}
variable (P : Needle O hl T f)

abbrev farm := P.sil.farm
abbrev space := P.sil.space

abbrev hyper : ELine P.farm.gd := P.hor.line

def xi : EPicR P.farm.special.gd :=
  f.unitSlope • EPicR.pull P.farm.gdSp (EPicR.cls P.hyper)

def base : P.space ⟶ O.space ×ₛ f.land := Space.prod.lift P.sil.map P.dir

section
variable {A : R.Alg}

/-- Coordinate law between two points. -/
def Whips (x y : P.space A) (a : S.Animator O.level A) : Prop :=
  ∀ {z}, f.Represents z (P.dir.app x) →
    f.Represents (f.whip hl (f.gnat (P.sil.t.app x)) a z) (P.dir.app y)

/-- When x lies on sp, y is obtained by a special actor. -/
def Tracks (x y : P.space A) (a : S.Actor O.level A) : Prop :=
  ∀ (h : P.sil.t.app x = (0 : R.Coord A)), ∃ ha : a.Fits 0,
    (P.sil.spAct.act a ⟨x,h⟩ ha).1 = y

/-- Aero label with error e. -/
def Visits (N : Precision S) (x : P.space A) (e : S.inputs A)
    (a : S.Animator O.level A) : Prop :=
  a.Okay hl (f.gnat (P.sil.t.app x)) (T.adjust N (P.sil.t.app x) e)

variable {P} {N : Precision S}

lemma Visits.map {x : P.space A} {e a} (h : P.Visits N x e a) {B} (φ : A ⟶ B) :
    P.Visits N (P.space.map φ x) (S.inputs.map φ e) (Animator.map φ a) := by
  unfold Visits
  erw [P.sil.t.naturality, ← T.map_adjust, ← f.gnat_map]
  exact Animator.Okay.map h φ

end

/-- Equality of all vertical readings. -/
def Same (L : ValEnv R.k) (x y : P.space L.R) : Prop :=
  ∀ (hx : P.farm.param.val x ≠ 0) (hy : P.farm.param.val y ≠ 0),
    VDivR.eval L x hx = VDivR.eval L y hy

/-- Animator lifts with tag errors, and semantic laws. -/
structure Shake (N : Precision S) where
  lift {A} (x : P.space A) (e : S.inputs A) (a : S.Animator O.level A)
    (h : P.Visits N x e a) : P.space A
  natural {A B} (φ : A ⟶ B) x e a h :
    P.space.map φ (lift x e a h) = lift _ _ _ (h.map φ)
  over {A} (x : P.space A) e a h :
    P.sil.map.app (lift x e a h) = O.lift _ a.a (P.sil.map.app x) h.1
      (T.allowed_adjust _ _ _)
  aero {A} (x : P.space A) e a h : P.Whips x (lift x e a h) a
  special {A} (x : P.space A) e a h : P.Tracks x (lift x e a h) a.a
  same (L : ValEnv R.k) x e a h : P.Same L x (lift x e a h)

/-- The correction scalar at a point. -/
def drift {A} (x : P.space A) : A :=
  core.proj R.p A (f.gnat (P.sil.t.app x))

/-- No component with excessively large order of U.

We state only an existential version. -/
def Rounded : Prop :=
  ∀ p, P.farm.param.RootPoint p →
    ∃ (a : P.farm.param.Touch) (z : S.LandVec a.A.R),
      a.center = p ∧ IsAlgClosed a.A.K ∧
        f.Represents z (P.dir.app a.x) ∧ z.u ∣ P.drift a.x

/-- Invariance of vertical readings when varying only U in a non-U
pivot chart. Use where both readings are defined (t nonzero). -/
def Radial : Prop :=
  ∀ (L : ValEnv R.k) [IsAlgClosed L.K]
    (x y : P.space L.R) (z w : S.LandVec L.R),
    P.sil.map.app x = P.sil.map.app y →
    f.Represents z (P.dir.app x) →
    f.Represents w (P.dir.app y) →
    (∀ j i, landCoord z j i = landCoord w j i) →
    (∃ j i, IsUnit (landCoord z j i)) →
    P.drift x ∣ w.u - z.u →
    P.Same L x y

structure Sound (N : Precision S) : Prop where
  layer : O.Valid
  charted : Charted P.space
  normal : NormalP P.space
  proper : PQPProper P.base
  iso : IsoAbove P.base (Space.ptMap (Space.prod.fst ..) ⁻¹' O.generic)
  dense : Dense (Space.ptMap P.sil.map ⁻¹' O.generic)
  ample : ∃ L : VLine P.farm.param, RelAmple P.base L.line.val
  fixed : P.hor.Fixes (f.boundary.pull P.dir)
  aero {A} (a : (f.air T hl).arr A) (x : P.space A) h :
    P.Whips x (P.sil.wind.act a x h) a.u
  special {A} (a : (f.air T hl).arr A) (x : P.space A) h :
    P.Tracks x (P.sil.wind.act a x h) a.u.a
  shake : Nonempty (P.Shake N)
  rounded : P.Rounded
  radial : P.Radial

end Needle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
