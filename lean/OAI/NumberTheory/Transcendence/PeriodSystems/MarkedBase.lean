module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Basic

/-!
# Geometric bases with marked covers

A marked base is a smooth, geometrically connected model over a number field
equipped with a chosen universal covering of its complex points. Affine probes
allow evaluation of functions at complex points with a lift to the cover.
These probes can be localized, and both their affine and target base can be
changed compatibly with the resulting maps of lifted points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open AlgebraicGeometry CategoryTheory

variable {K L M : IntermediateField ℚ ℂ}

abbrev fieldInclusion (h : K ≤ L) : K →+* L := (IntermediateField.inclusion h).toRingHom

theorem fieldInclusion_comp (h : L ≤ M) (i : K ≤ L) :
    (fieldInclusion h).comp (fieldInclusion i) = fieldInclusion (i.trans h) := rfl

/-- Smooth geometrically connected model over a number field;
quasi-projective over qbar. With a universal cover of complex points. -/
structure MarkedBase where
  field : IntermediateField ℚ ℂ
  [finite : FiniteDimensional ℚ field]
  field_le_qbar : field ≤ qbar
  model : SchFT field
  [smooth : Smooth model.π]
  [geometricallyConnected : GeometricallyConnected model.π]
  quasiProjective : IsQuasiProjective (model.baseChange (Sp.map (fieldInclusion field_le_qbar))).π
  Cover : Type
  [topology : TopologicalSpace Cover]
  [simple : SimplyConnectedSpace Cover]
  coveringPoint : Cover → model.pt (Sp.pt (algebraMap field ℂ))
  covering : IsCoveringMap coveringPoint
  surj : Function.Surjective coveringPoint

attribute [instance] MarkedBase.finite MarkedBase.smooth MarkedBase.geometricallyConnected MarkedBase.topology MarkedBase.simple

variable {V W Z : MarkedBase}

abbrev MarkedBase.baseChange (W : MarkedBase) (h : W.field ≤ K) : SchFT K :=
  W.model.baseChange (Sp.map (fieldInclusion h))

/-- Map of bases over inclusion of number fields, with chosen continuous
lift to universal covers. -/
structure MarkedBaseMap (V W : MarkedBase) where
  le : W.field ≤ V.field
  f : V.model.X ⟶ W.model.X
  over : f ≫ W.model.π = V.model.π ≫ Sp.map (fieldInclusion le)
  lift : V.Cover → W.Cover
  continuous : Continuous lift
  coveringPoint (t : V.Cover) : (W.coveringPoint (lift t)).val = f.pt (V.coveringPoint t).val

structure AffineProbe (W : MarkedBase) (K : IntermediateField ℚ ℂ) where
  le : W.field ≤ K
  field_le_qbar : K ≤ qbar
  A : Type
  [ring : CommRing A]
  [alg : Algebra K A]
  [smooth : Algebra.Smooth K A]
  f : Sp A ⟶ W.model.X
  over : f ≫ W.model.π = Sp.map (algebraMap K A) ≫ Sp.map (fieldInclusion le)

attribute [instance] AffineProbe.ring AffineProbe.alg AffineProbe.smooth

namespace AffineProbe
variable (P : AffineProbe W K)

def chart : Sp P.A ⟶ (W.baseChange P.le).X :=
  (W.model.cart (Sp.map (fieldInclusion P.le))).pb.lift P.f _ P.over

def IsChart : Prop := IsOpenImmersion P.chart

abbrev Points := Sol (algebraMap K ℂ) P.A

/-- Complex points with lift of their image. -/
def LiftedPoint := {z : P.Points × W.Cover // (W.coveringPoint z.2).val = P.f.pt z.1.pt}

instance : TopologicalSpace P.LiftedPoint := inferInstanceAs (TopologicalSpace (Subtype _))

def point (v : P.LiftedPoint) : P.Points := v.val.1
def lift (v : P.LiftedPoint) : W.Cover := v.val.2
def eval (v : P.LiftedPoint) : P.A →ₐ[K] ℂ := Sol.equivAlgHom (P.point v)

lemma coveringPoint (v : P.LiftedPoint) : (W.coveringPoint (P.lift v)).val = P.f.pt (P.point v).pt := v.property

structure Hom (P : AffineProbe W K) (Q : AffineProbe W L) where
  le : L ≤ K
  r : Q.A →+* P.A
  comm (a : L) : r (algebraMap L Q.A a) = algebraMap K P.A (fieldInclusion le a)
  over : Sp.map r ≫ Q.f = P.f

variable {P}

namespace Hom
variable {Q : AffineProbe W L} (g : Hom P Q)

def mapPoint (x : P.Points) : Q.Points :=
  ⟨x.toRingHom.comp g.r, fun b => by
    change x (g.r _) = _
    rw [g.comm, x.commutes]
    rfl⟩

def map (v : P.LiftedPoint) : Q.LiftedPoint :=
  ⟨⟨g.mapPoint (P.point v), P.lift v⟩, by
    change (W.coveringPoint (P.lift v)).val = _
    rw [P.coveringPoint, ← g.over, Scheme.pt.pt_comp, Sp.map_pt, Sol.toRingHom_pt]; rfl⟩

theorem lift_map (v : P.LiftedPoint) : Q.lift (g.map v) = P.lift v := rfl

theorem eval_map (v : P.LiftedPoint) (a : Q.A) : Q.eval (g.map v) a = P.eval v (g.r a) := rfl

def algHom {Q : AffineProbe W K} (g : Hom P Q) : Q.A →ₐ[K] P.A :=
  ⟨g.r, g.comm⟩

end Hom

abbrev push (P : AffineProbe V K) (j : MarkedBaseMap V W) : AffineProbe W K where
  le := j.le.trans P.le
  field_le_qbar := P.field_le_qbar
  A := P.A
  f := P.f ≫ j.f
  over := by rw [Category.assoc, j.over, ← Category.assoc, P.over, Category.assoc,
    ← Sp.map_comp, fieldInclusion_comp]

def mapPush (P : AffineProbe V K) (j : MarkedBaseMap V W) (v : P.LiftedPoint) : (P.push j).LiftedPoint :=
  ⟨⟨P.point v, j.lift (P.lift v)⟩, by
    change (W.coveringPoint (j.lift (P.lift v))).val = (P.f ≫ j.f).pt (P.point v).pt
    rw [j.coveringPoint, P.coveringPoint, Scheme.pt.pt_comp]⟩

variable (P)

abbrev pull (B : Type) [CommRing B] [Algebra K B] [Algebra.Smooth K B]
    (f : P.A →ₐ[K] B) : AffineProbe W K where
  le := P.le
  field_le_qbar := P.field_le_qbar
  A := B
  f := Sp.map f.toRingHom ≫ P.f
  over := by
    have e : f.toRingHom.comp (algebraMap _ _) = algebraMap K _ :=
      RingHom.ext f.commutes
    rw [Category.assoc, P.over, ← Category.assoc, ← Sp.map_comp, e]

def pulled {B : Type} [CommRing B] [Algebra K B] [Algebra.Smooth K B]
    (f : P.A →ₐ[K] B) : Hom (P.pull B f) P :=
  ⟨le_rfl, f.toRingHom, f.commutes, rfl⟩

local instance smoothAway (a : P.A) : Algebra.Smooth K (Localization.Away a) :=
  Algebra.Smooth.comp K P.A _

abbrev away (a : P.A) : AffineProbe W K :=
  P.pull (Localization.Away a) (IsScalarTower.toAlgHom ..)

def awayMap (a : P.A) : Hom (P.away a) P :=
  P.pulled _

/-! ## Some basic operations -/

theorem continuous_point : Continuous P.point :=
  continuous_subtype_val.fst

theorem continuous_eval (a : P.A) : Continuous (fun v => P.eval v a) :=
  (Sol.continuous_apply a).comp P.continuous_point

theorem continuous_lift : Continuous P.lift :=
  continuous_subtype_val.snd

theorem continuous_iff {T : Type*} [TopologicalSpace T] {f : T → P.LiftedPoint} :
    Continuous f ↔ Continuous (fun t => P.point (f t)) ∧ Continuous (fun t => P.lift (f t)) :=
  ⟨fun h => ⟨P.continuous_point.comp h, P.continuous_lift.comp h⟩,
    fun h => (h.1.prodMk h.2).subtype_mk _⟩

theorem liftedPoint_ext {v w : P.LiftedPoint} (hx : P.eval v = P.eval w) (ht : P.lift v = P.lift w) : v = w :=
  Subtype.ext (Prod.ext (Sol.equivAlgHom.injective hx) ht)

theorem continuous_mapPush (P : AffineProbe V K) (j : MarkedBaseMap V W) :
    Continuous (P.mapPush j) :=
  ((P.push j).continuous_iff).mpr ⟨P.continuous_point, j.continuous.comp P.continuous_lift⟩

namespace Hom

def id (P : AffineProbe W K) : Hom P P :=
  ⟨le_rfl, RingHom.id _, fun _ => rfl, by rw [Sp.map_id, Category.id_comp]⟩

variable {P} {Q : AffineProbe W L} (g : Hom P Q)

theorem continuous_mapPoint : Continuous g.mapPoint :=
  (Sol.continuous_iff _).mpr (fun a => Sol.continuous_apply (g.r a))

theorem continuous : Continuous g.map :=
  Q.continuous_iff.mpr ⟨g.continuous_mapPoint.comp P.continuous_point, P.continuous_lift⟩

def trans {R : AffineProbe W M} (h : Hom Q R) : Hom P R where
  le := h.le.trans g.le
  r := g.r.comp h.r
  comm a := by rw [RingHom.comp_apply, h.comm, g.comm]; rfl
  over := by rw [Sp.map_comp, Category.assoc, h.over, g.over]

def push (j : MarkedBaseMap W Z) : Hom (P.push j) (Q.push j) where
  le := g.le
  r := g.r
  comm := g.comm
  over := by
    change Sp.map g.r ≫ (Q.f ≫ j.f) = P.f ≫ j.f
    rw [← Category.assoc, g.over]

def liftAway {a : Q.A} (h : IsUnit (g.r a)) : Hom P (Q.away a) where
  le := g.le
  r := IsLocalization.Away.lift a h
  comm b := by
    change IsLocalization.Away.lift (S := Localization.Away a) a h _ = _
    rw [IsScalarTower.algebraMap_apply _ Q.A (Localization.Away a),
      IsLocalization.Away.lift_eq]
    exact g.comm b
  over := by
    change Sp.map (IsLocalization.Away.lift a h) ≫
      (Sp.map (algebraMap Q.A (Localization.Away a)) ≫ _) = _
    rw [← Category.assoc, ← Sp.map_comp, IsLocalization.Away.lift_comp, g.over]

theorem liftAway_r {a : Q.A} (h : IsUnit (g.r a)) (b : Q.A) :
    (g.liftAway h).r ((Q.awayMap a).r b) = g.r b :=
  IsLocalization.Away.lift_eq (S := Localization.Away a) a h b

end Hom

theorem away_unit (a : P.A) : IsUnit ((P.awayMap a).r a) :=
  IsLocalization.Away.algebraMap_isUnit a

/-- Push and localization commute up to identification. -/
def pushAwayMap (P : AffineProbe V K) (j : MarkedBaseMap V W) (a : P.A) :
    Hom ((P.away a).push j) ((P.push j).away a) :=
  ⟨le_rfl, RingHom.id _, fun _ => rfl, by
    rw [Sp.map_id, Category.id_comp]
    exact (Category.assoc _ _ _).symm⟩

end AffineProbe

namespace MarkedBaseMap

def id (W : MarkedBase) : MarkedBaseMap W W where
  le := le_rfl
  f := 𝟙 _
  over := by
    change _ = _ ≫ Sp.map (RingHom.id W.field)
    rw [Sp.map_id, Category.id_comp, Category.comp_id]
  lift t := t
  continuous := continuous_id
  coveringPoint t := by simp

def trans (i : MarkedBaseMap V W) (j : MarkedBaseMap W Z) : MarkedBaseMap V Z where
  le := j.le.trans i.le
  f := i.f ≫ j.f
  over := by rw [Category.assoc, j.over, ← Category.assoc, i.over, Category.assoc,
    ← Sp.map_comp, fieldInclusion_comp]
  lift t := j.lift (i.lift t)
  continuous := j.continuous.comp i.continuous
  coveringPoint t := by rw [j.coveringPoint, i.coveringPoint, Scheme.pt.pt_comp]

end MarkedBaseMap

end OAI.NumberTheory.Transcendence.PeriodSystems
