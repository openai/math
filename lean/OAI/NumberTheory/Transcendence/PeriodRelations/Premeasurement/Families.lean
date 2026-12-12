module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Affine
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Existence
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubble
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSurvival


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

local notation "κCx" => Sp.pt ζ

open MumfordTate.M hiding Farm

/-! ## Orchards -/
namespace Orchard

variable {S X : SchFT k₀}

/-- Complex open corresponding to an open subscheme. -/
abbrev copen (U : S.X.Opens) : Set (S.pt κCx) :=
  Set.range (S.openImm U).pt

/-- Over an open `U` of X, triviality of the family via the given
projection and the projection away from the pencil coordinate. -/
def TrivialOver {E : Type} [TopologicalSpace E] (p : S ⟶ X)
    (f : S.pt κCx → E × ℂ) (U : X.X.Opens) : Prop :=
  IsHomeomorph
    (fun x : (S.openSub (p.hom ⁻¹ᵁ U)).pt κCx =>
      ((p.openSub (p.hom ⁻¹ᵁ U) U le_rfl).pt x, (f ((S.openImm _).pt x)).1))

end Orchard

open Orchard Pencil Betti

/-- The tame family for a Farm, with Picard-Lefschetz geometry. -/
structure Orchard (F : Farm ζ) where
  S : SchFT k₀
  p : S ⟶ F.X
  σ : Type
  [finite : Fintype σ]
  f : C(S.pt κCx, (σ → ℂ) × ℂ)
  good : Set ((σ → ℂ) × ℂ)
  s : σ → ℂ
  nodes : Set (PB f s)
  proper : IsProperMap f
  open_good : IsOpen good
  path_good : IsPathConnected good
  smooth : Smooth S.π
  path_S : PathConnectedSpace (S.pt κCx)
  trivial (U : F.X.X.Opens) : U ≤ F.U → TrivialOver p f U
  move_boundary (x : S.pt κCx) :
    x ∉ copen (p.hom ⁻¹ᵁ F.U) → CanMove f (copen (p.hom ⁻¹ᵁ F.U)) x
  move_good (x : S.pt κCx) :
    f x ∈ good → CanMove f (copen (p.hom ⁻¹ᵁ F.W)) x
  pencil : IsPencil F.d f good s nodes

attribute [instance] Orchard.finite Orchard.path_S

namespace Orchard

variable {F : Farm ζ} (G : Orchard F)

abbrev E := G.σ → ℂ
abbrev P := G.E × ℂ

abbrev overOpen (U : F.X.X.Opens) := G.S.openSub (G.p.hom ⁻¹ᵁ U)
abbrev inc (U : F.X.X.Opens) : G.overOpen U ⟶ G.S := G.S.openImm _
abbrev pOpen (U : F.X.X.Opens) : G.overOpen U ⟶ F.X.openSub U :=
  G.p.openSub _ U le_rfl

def fOpen (U : F.X.X.Opens) : C((G.overOpen U).pt κCx, G.P) :=
  ⟨fun x => G.f ((G.inc U).pt x),
    G.f.continuous.comp (((G.inc U).hom.continuous_pt.comp continuous_subtype_val).subtype_mk _)⟩

lemma trivial' {U : F.X.X.Opens} (hU : U ≤ F.U) :
    IsHomeomorph (fun x => ((G.pOpen U).pt x, (G.fOpen U x).1)) :=
  G.trivial U hU

lemma trivial_pencil {U : F.X.X.Opens} (hU : U ≤ F.U) :
    IsHomeomorph (fun x : Pencil.PB (G.fOpen U) G.s => (G.pOpen U).pt x.val.1) :=
  Pencil.homeo_PB (G.fOpen U).continuous (G.trivial' hU) G.s

end Orchard

/-! ## Cusp -/
section
open Limits Polynomial

namespace CuspBase

/-- Base-change an ambient `T` to the affine line. -/
abbrev Space (T : SchFT k₀) : Scheme := pullback T.π (Sp.map (C (R:=k₀)))

/-- Inclusion at zero. -/
def zero (T : SchFT k₀) : T.X ⟶ Space T :=
  pullback.lift (𝟙 _) (T.π ≫ Sp.map (evalRingHom 0)) (by
    rw [Category.id_comp, Category.assoc, ← Sp.map_comp,
      show (evalRingHom (0 : k₀)).comp C = .id _ from RingHom.ext fun _ => eval_C,
      Sp.map_id, Category.comp_id])

abbrev map {Y : SchFT k₀[X]} (T : SchFT k₀) (p : Y.X ⟶ T.X)
    (h : p ≫ T.π = Y.π ≫ Sp.map C) : Y.X ⟶ Space T :=
  pullback.lift p Y.π h

end CuspBase

open CuspBase

/-- The affine family is marked via `b` (`Beacon`).

* `H` is the section cutting out the naive extension of the
  family to the affine line.
* `p` presents the map to this extension, bijective on complex
  points in the ordinary locus.
* `T` is the ambient scheme. In the application we have additional
  hypotheses (projective, smooth of dimension r+1, etc.).
-/
structure CuspWitnessK
    {α : Type} {r : ℕ} {F : Cube α ⥤ SchFT k₀[X]}
    (b : Beacon F r) (d : k₀[X]) (T : SchFT k₀) where
  p : (F.obj Cube.empty).X ⟶ T.X
  over : p ≫ T.π = (F.obj Cube.empty).π ≫ Sp.map C
  x : T.X ⟶ PSpace (Fin (r+2))
  finite : IsFinite (prod.lift T.π x)
  surj : Surjective (prod.lift T.π x)
  faces (i) : b.face i = {y | (p ≫ x) y ∉ PSpace.chart i}
  H : (Space T).Raw
  reg : ((pullback.fst _ _ ≫ x).lineMap (PSpace.O1 _ ^ (r+2))).Reg H
  center : (zero T).rawMap H = x.rawMap (∏ i, PSpace.X i)
  image (y : (F.obj Cube.empty).X) : ¬IsUnit (H (map T p over y))
  bij (t : (Sp k₀[X]).pt ℂ) (ht : t.toRingHom d ≠ 0) :
    Set.BijOn (map T p over).pt
      {y | (F.obj Cube.empty).π.pt y = t}
      {z | (pullback.snd _ _ : Space T ⟶ _).pt z = t ∧ ¬IsUnit (H z.support)}

end

/-! ## Slice geometry -/
section
open Limits

abbrev ordBase (L : LineGeometry k₀) : Sp L.line.R ⟶ Sp k₀ :=
  L.ordAff ≫ Sp.map Polynomial.C

namespace Orchard

variable {F : Farm ζ} {T : Scheme.{0}} {Y : SFT T}

/-- A piece of the good-locus family pulled to a base scheme. -/
structure Slice (G : Orchard F) {T : Scheme.{0}} (d : T ⟶ Sp k₀)
    (Y : SFT T) where
  g : C(d.An κCx, G.good)
  map : Y.X ⟶ G.S.X
  over : map ≫ G.S.π = Y.π ≫ d
  bij (t : d.An κCx) :
    Set.BijOn map.pt {x | Y.π.pt x = t.val}
      {y | ∃ hy : G.S.π.pt y = κCx, G.f ⟨y,hy⟩ = g t}
  closed : IsClosedImmersion (prod.lift Y.π (map ≫ G.p.hom))
  smooth : Smooth Y.π
  dim (y : Y.X) : Y.π.rdim y = F.r
  snc : Y.π.SNC (fun i ↦ (F.D i).comap (map ≫ G.p.hom))

namespace Slice

variable {d : T ⟶ Sp k₀} {G : Orchard F}

abbrev p (A : Slice G d Y) : Y.X ⟶ F.X.X := A.map ≫ G.p.hom

abbrev D (A : Slice G d Y) (i : Fin F.n) := (F.D i).comap A.p

structure IsCube (K : Cube (Fin F.n) ⥤ SFT T) (A : Slice G d (K.obj Cube.empty)) : Prop where
  cartesian : Cube.IsCartesian K
  closed {a b} (f : a ⟶ b) : IsClosedImmersion (K.map f).hom
  range (i : Fin F.n) : Set.range (K.map (Cube.stop (.one i))).hom = (A.D i).support

end Slice

/-- A measuring curve in the parameter space. The slice compares
the ordinary locus with the good family. The witness, on the other
hand, compares the cusp with a naive degeneration; it need not know
anything about the map into the good family. -/
structure Curve (G : Orchard F) where
  m : ℕ
  C : NcfLine (Cube (Fin F.n)) (Fin m) k₀
  beacon : C.Beacon F.r
  witness : CuspWitnessK beacon C.d F.X
  slice : G.Slice (ordBase C.toLineGeometry) (C.ordinary.obj Cube.empty)
  cube : slice.IsCube _

/-- Measuring curves can capture loops. -/
def HasCurves (G : Orchard F) : Prop :=
  ∀ {x : G.good} {n : ℕ} (γ : Fin n → Curves.πpath x x),
    ∃ B : G.Curve, 2 ≤ B.C.d.natDegree ∧ Captures B.slice.g γ

end Orchard
end

/-! ## Interfaces -/

/-- Geometry. -/
def Orchards : Prop :=
  ∀ {k₀ : Type} [Field k₀] [CharZero k₀] {ζ : k₀ →+* ℂ} (F : Farm ζ),
    ∃ G : Orchard F, G.HasCurves

/-- Surviving beacon. -/
def SurvivalK : Prop :=
  ∀ [StiffGeometry] {k₀ : Type} [Field k₀] [CharZero k₀] (ζ : k₀ →+* ℂ)
    {n r : ℕ} (S : Scene n r k₀) (T : SchFT k₀), IsProjective T.π →
    CuspWitnessK S.beacon S.d T →
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : S.plane ζ, ‖(z : ℂ)‖ ≤ ε →
      ∃ v : S.B ζ z ℤ, S.FromCusp ζ z v ∧ Bright v

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
