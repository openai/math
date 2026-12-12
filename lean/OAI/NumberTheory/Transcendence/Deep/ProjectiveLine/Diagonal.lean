module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line

/-!
# The two-chart computation off the diagonal

We give a units calculation underlying the linear equivalence of the
diagonal of the projective line with the sum of horizontal and vertical
divisors at infinity. We formulate it for any two everywhere-distinct
morphisms x,y to the projective line, e.g. the coordinates off the diagonal.

This is phrased in terms of binary open covers (`TwoCover`), units on
overlaps, and how these pull back, for direct use with Mayer–Vietoris
to get the diagonal formula in cohomology.

The two-chart cover on the line comes with its coordinate as overlap
unit. Cover now by the locus of x finite, and that of y finite. On the
overlap we have the unit x-y. This equals the pulled-back coordinate
under x, up to units extending to one of the two opens, and allowing
refinement of the cover. Similarly for y-x and y if we swap the opens.
See `ProjectiveLine.Apart.pair`.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}}

/-- A binary open cover. -/
structure TwoCover (X : Scheme.{0}) where
  U : X.Opens
  V : X.Opens
  W : X.Opens
  sup_eq : U ⊔ V = ⊤
  inter : W = U ⊓ V

namespace TwoCover

def ofSup (U V : X.Opens) (h : U ⊔ V = ⊤) : TwoCover X :=
  ⟨U, V, U ⊓ V, h, rfl⟩

variable (C : TwoCover X) (D : TwoCover Y) (f : X ⟶ Y)

lemma left_le : C.W ≤ C.U := C.inter ▸ inf_le_left

lemma right_le : C.W ≤ C.V := C.inter ▸ inf_le_right

def left : C.W.toScheme ⟶ C.U.toScheme := X.homOfLE C.left_le

def right : C.W.toScheme ⟶ C.V.toScheme := X.homOfLE C.right_le

@[reassoc] lemma left_ι : C.left ≫ C.U.ι = C.W.ι :=
  X.homOfLE_ι _

@[reassoc] lemma right_ι : C.right ≫ C.V.ι = C.W.ι :=
  X.homOfLE_ι _

def flip : TwoCover X :=
  ⟨C.V, C.U, C.W, (sup_comm ..).trans C.sup_eq, C.inter.trans (inf_comm ..)⟩

/-- That the morphism takes each open to its counterpart. -/
structure Maps : Prop where
  u : C.U ≤ f ⁻¹ᵁ D.U
  v : C.V ≤ f ⁻¹ᵁ D.V

variable {C D f}

namespace Maps

lemma w (h : C.Maps D f) : C.W ≤ f ⁻¹ᵁ D.W := by
  rw [D.inter, Scheme.Hom.preimage_inf]
  exact le_inf (C.left_le.trans h.u) (C.right_le.trans h.v)

variable (h : C.Maps D f)

def resU : C.U.toScheme ⟶ D.U.toScheme := f.resLE _ _ h.u

def resV : C.V.toScheme ⟶ D.V.toScheme := f.resLE _ _ h.v

def resW : C.W.toScheme ⟶ D.W.toScheme := f.resLE _ _ h.w

@[reassoc] lemma resU_ι : h.resU ≫ D.U.ι = C.U.ι ≫ f :=
  f.resLE_comp_ι _

@[reassoc] lemma resV_ι : h.resV ≫ D.V.ι = C.V.ι ≫ f :=
  f.resLE_comp_ι _

@[reassoc] lemma resW_ι : h.resW ≫ D.W.ι = C.W.ι ≫ f :=
  f.resLE_comp_ι _

@[reassoc] lemma resW_left : h.resW ≫ D.left = C.left ≫ h.resU := by
  rw [← cancel_mono D.U.ι, Category.assoc, left_ι, resW_ι, Category.assoc, resU_ι, left_ι_assoc]

@[reassoc] lemma resW_right : h.resW ≫ D.right = C.right ≫ h.resV := by
  rw [← cancel_mono D.V.ι, Category.assoc, right_ι, resW_ι, Category.assoc, resV_ι, right_ι_assoc]

end Maps

lemma isPullback (C : TwoCover X) : IsPullback C.left C.right C.U.ι C.V.ι := by
  obtain ⟨U, V, _, _, rfl⟩ := C
  exact isPullback_opens_inf U V

abbrev Units (C : TwoCover X) := Γ(C.W.toScheme, ⊤)ˣ

end TwoCover

namespace ProjectiveLine

/-- The standard cover. -/
def cover (S : Scheme.{0}) : TwoCover (ProjectiveLine S) :=
  .ofSup (chart S 0) (chart S 1) (chart_zero_sup_one S)

lemma cover_map (f : X ⟶ Y) : (cover X).Maps (cover Y) (map f) :=
  ⟨(map_preimage_chart f 0).ge, (map_preimage_chart f 1).ge⟩

lemma lands_cover (S : Scheme.{0}) : Lands (cover S).W.ι 0 :=
  fun x _ => x.property.1

lemma lands_cover_one (S : Scheme.{0}) : Lands (cover S).W.ι 1 :=
  fun x _ => x.property.2

def overlap (S : Scheme.{0}) : (cover S).Units :=
  ((isUnit_coord_iff (lands_cover S) zero_ne_one).mpr (lands_cover_one S)).unit

lemma overlap_val (S : Scheme.{0}) : (overlap S).1 = (lands_cover S).coord := rfl

lemma map_overlap (f : X ⟶ Y) :
    (cover_map f).resW.unitMap (overlap Y) = overlap X := by
  apply Units.ext
  rw [Scheme.Hom.val_unitMap, overlap_val, overlap_val, ← coord_comp]
  exact (coord_congr (cover_map f).resW_ι _ ((lands_cover X).map f)).trans
    (coord_map _ f)

/-- `u` represents `x`'s overlap unit, allowing refinement and adjustment
by a factor extending to the second open. -/
def Adjusts (x : X ⟶ ProjectiveLine S) (C : TwoCover X) (u : C.Units) : Prop :=
  ∃ (D : TwoCover X) (hD : D.Maps C (𝟙 X)) (hx : D.Maps (cover S) x)
    (v : Γ(D.V.toScheme, ⊤)ˣ),
    hD.resW.unitMap u = hx.resW.unitMap (overlap S) * D.right.unitMap v

/-- Two morphisms over the same base which differ at every point. -/
structure Apart (x y : X ⟶ ProjectiveLine S) : Prop where
  over : x ≫ π S = y ≫ π S
  ne_pt {K : Type} [Field K] (p : X.pt K) : x.pt p ≠ y.pt p

namespace Apart

variable {x y : X ⟶ ProjectiveLine S}

lemma symm (h : Apart x y) : Apart y x :=
  ⟨h.over.symm, fun p => (h.ne_pt p).symm⟩

lemma comp (h : Apart x y) (f : Y ⟶ X) : Apart (f ≫ x) (f ≫ y) :=
  ⟨by rw [Category.assoc, Category.assoc, h.over], fun p => by
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp]; exact h.ne_pt (f.pt p)⟩

private lemma point (a : X) : ∃ (K : Type) (_ : Field K) (p : X.pt K), p.support = a :=
  ⟨X.residueField a, inferInstance, ⟨X.fromSpecResidueField a⟩, Scheme.fromSpecResidueField_apply ..⟩

private lemma unit {t : Γ(X, ⊤)} (h : ∀ {K : Type} [Field K] (p : X.pt K), p.evalΓ t ≠ 0) :
    IsUnit t := by
  apply X.toRingedSpace.isUnit_of_isUnit_germ ⊤ t
  intro a _
  obtain ⟨K, _, p, rfl⟩ := point a
  exact (X.mem_basicOpen t p.support trivial).mp
    ((p.support_basicOpen_iff_evalΓ t).mpr (isUnit_iff_ne_zero.mpr (h p)))

lemma mkPt_ne (h : Apart x y) {i j : Fin 2} (hx : Lands x i) (hy : Lands y j)
    {K : Type} [Field K] (p : X.pt K) :
    mkPt i ((x ≫ π S).pt p) (p.evalΓ hx.coord) ≠
    mkPt j ((x ≫ π S).pt p) (p.evalΓ hy.coord) := by
  rw [← mk_pt, hx.mk_coord, h.over, ← mk_pt, hy.mk_coord]
  exact h.ne_pt p

lemma unit_sub (h : Apart x y) (hx : Lands x 0) (hy : Lands y 0) :
    IsUnit (hx.coord - hy.coord) :=
  unit fun p => by
    rw [map_sub, sub_ne_zero]
    exact fun e => h.mkPt_ne hx hy p ((mkPt_inj ..).mpr ⟨rfl, e⟩)

lemma unit_cross (h : Apart x y) (hx : Lands x 1) (hy : Lands y 0) :
    IsUnit (1 - hx.coord * hy.coord) :=
  unit fun p => by
    rw [map_sub, sub_ne_zero, map_one, map_mul]
    exact fun e => h.mkPt_ne hx hy p ((mkPt_eq_iff one_ne_zero ..).mpr ⟨rfl, e.symm⟩)

lemma finite_cover (h : Apart x y) :
    x ⁻¹ᵁ chart S 0 ⊔ y ⁻¹ᵁ chart S 0 = ⊤ := by
  refine top_le_iff.mp fun a _ => ?_
  change x a ∈ chart S 0 ∨ y a ∈ chart S 0
  obtain ⟨K, _, p, rfl⟩ := point a
  rw [← Scheme.pt.support_pt, ← Scheme.pt.support_pt]
  by_contra! he
  apply h.ne_pt p
  exact (eq_center_pt_of_notMem _ one_ne_zero he.1).trans (Eq.trans
    (congrArg (infty S).pt (by rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, h.over]))
    (eq_center_pt_of_notMem _ one_ne_zero he.2).symm)

private lemma coord_pull {i : Fin 2} {z : Y ⟶ ProjectiveLine S} (f : Y ⟶ X)
    (hx : Lands x i) (hz : Lands z i) (w : f ≫ x = z) :
    f.appTop hx.coord = hz.coord := by
  rw [← coord_comp]
  exact coord_congr w _ _

private lemma adjusts (h : Apart x y)
    (C : TwoCover X) (hU : C.U = x ⁻¹ᵁ chart S 0) (hV : C.V = y ⁻¹ᵁ chart S 0)
    (hx : Lands (C.W.ι ≫ x) 0) (hy : Lands (C.W.ι ≫ y) 0)
    (u : C.Units) (hu : u.val = hx.coord - hy.coord) :
    Adjusts x C u := by
  let D := TwoCover.ofSup C.U (C.V ⊓ x ⁻¹ᵁ chart S 1) (by
    rw [sup_inf_left, C.sup_eq, top_inf_eq, hU,
      ← Scheme.Hom.preimage_sup, chart_zero_sup_one, Scheme.Hom.preimage_top])
  have g : D.Maps C (𝟙 X) := ⟨le_rfl, inf_le_left⟩
  have f : D.Maps (cover S) x := ⟨hU.le, inf_le_right⟩
  have x1 : Lands (D.V.ι ≫ x) 1 := fun a _ => a.property.2
  have y0 : Lands (D.V.ι ≫ y) 0 := fun a _ => hV.le a.property.1
  have t := (h.comp D.V.ι).unit_cross x1 y0
  refine ⟨D, g, f, t.unit, Units.ext ?_⟩
  have xa : Lands (D.W.ι ≫ x) 0 := fun a _ => hU.le a.property.1
  have xb : Lands (D.W.ι ≫ x) 1 := fun a _ => a.property.2.2
  have ya : Lands (D.W.ι ≫ y) 0 := fun a _ => hV.le a.property.2.1
  rw [Scheme.Hom.val_unitMap, hu, map_sub, Units.val_mul, Scheme.Hom.val_unitMap,
    overlap_val, Scheme.Hom.val_unitMap, IsUnit.unit_spec, map_sub, map_one, map_mul,
    coord_pull _ hx xa (by rw [g.resW_ι_assoc, Category.id_comp]),
    coord_pull _ hy ya (by rw [g.resW_ι_assoc, Category.id_comp]),
    coord_pull _ (lands_cover S) xa f.resW_ι,
    coord_pull _ x1 xb (D.right_ι_assoc x), coord_pull _ y0 ya (D.right_ι_assoc y),
    mul_sub, mul_one, ← mul_assoc, coord_mul_coord _ _ zero_ne_one, one_mul]

/-- The two-charts computation: the overlap units for x,y match
if we reverse cover and allow refinement, extension, and a sign. -/
lemma pair (h : Apart x y) :
    ∃ (C : TwoCover X) (u : C.Units), Adjusts x C u ∧ Adjusts y C.flip (-u) := by
  let C := TwoCover.ofSup _ _ h.finite_cover
  have hx : Lands (C.W.ι ≫ x) 0 := fun a _ => a.property.1
  have hy : Lands (C.W.ι ≫ y) 0 := fun a _ => a.property.2
  have t := (h.comp C.W.ι).unit_sub hx hy
  refine ⟨C, t.unit, h.adjusts C rfl rfl hx hy _ rfl, h.symm.adjusts C.flip rfl rfl hy hx _ ?_⟩
  exact neg_sub ..

/-- Off the image of a section. -/
lemma of_section (s : S ⟶ ProjectiveLine S) (hs : s ≫ π S = 𝟙 S)
    (x : X ⟶ ProjectiveLine S) (hx : ∀ a, x a ∉ Set.range s) :
    Apart x (x ≫ π S ≫ s) where
  over := by rw [Category.assoc, Category.assoc, hs, Category.comp_id]
  ne_pt p e := hx p.support (by
    rw [← Scheme.pt.support_pt, e, Scheme.pt.support_pt]
    exact ⟨_, rfl⟩)

end Apart
end ProjectiveLine

end AlgebraicGeometry
