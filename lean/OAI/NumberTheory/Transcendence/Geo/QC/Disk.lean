module

public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.Katz.HolFunc
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Analytic scalars, particularly over a disk

* `HolFunc.holSection`: applying a holomorphic function to a section.
* `QC.diskOpens`, `QC.diskSections`: scalars on the analytification
  over a disk.
* `QC.IsDiskMap`: condition for a map from an affine ring to
  holomorphic functions (here we work over arbitrary opens). Such a
  map is flat.
* `QC.diskPt`, `IsDiskMap.parametrization`: the disk as an open set of
  the analytification.
* `QC.isDiskMap_poly`, `HolFunc.isDiskMap_polyAway`: special cases.

These are designed for GAGA applications.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open Analytic HolRing

variable {U : Opens ℂ}

section

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
variable (R : RingSh (TopSite Y)) {P : RingSh (TopSite Z)} {i : C(Z, Y)}
  [∀ y : Y, Algebra ℂ (R y)] [∀ y : Y, HolRing (R y)] [R.IsHol]

def RingSh.holScalar : ℂ →+* R.Sections :=
  RingSh.intoSections (fun y => algebraMap ℂ (R y))
    (fun c => Sheets.global_of_regAt fun y => R.regAt_algebraMap y c)

lemma RingSh.holScalar_apply (c : ℂ) (y : Y) (u : Unit) :
    R.holScalar c y u = algebraMap ℂ (R y) c := rfl

variable {R} (ρ : RingSh.Map (TopSite.map i) R P)

namespace HolFunc

/-- Evaluate at a global section, along a map over which the values land
in the domain. -/
def holPull (t : R.Sections) (ht : ∀ z, value (t (i z) ()) ∈ U) :
    HolFunc U →+* P.Sections :=
  RingSh.intoSections
    (fun z => (ρ z).comp (holEval (t (i z) ()) (ht z)).toRingHom)
    fun f => Sheets.global_of_regAt fun z =>
      ρ.regAt (RingSh.IsHol.regAt_op
        (fun _ : Unit => Sheets.global_iff_regAt.mp t.isGlobal (i z))
        (f.analyticAt_fn_single _ (ht z)))

lemma holPull_apply (t : R.Sections) (ht : ∀ z, value (t (i z) ()) ∈ U)
    (f : HolFunc U) (z : Z) (u : Unit) :
    holPull ρ t ht f z u = ρ z (holEval _ (ht z) f) := rfl

lemma holPull_X (t : R.Sections) (ht : ∀ z, value (t (i z) ()) ∈ U) :
    holPull ρ t ht (X U) = ρ.sections t := by
  ext; rw [holPull_apply, holEval_X]; rfl

lemma holPull_algebraMap (t : R.Sections) (ht : ∀ z, value (t (i z) ()) ∈ U) (c : ℂ) :
    holPull ρ t ht (algebraMap ℂ _ c) = ρ.sections (R.holScalar c) := by
  ext; rw [holPull_apply, AlgHom.commutes]; rfl

/-- Evaluate at a global section. -/
def holSection (t : R.Sections) (ht : ∀ y, value (t y ()) ∈ U) :
    HolFunc U →+* R.Sections :=
  holPull (.topId R) t ht

lemma holSection_apply (t : R.Sections) (ht : ∀ y, value (t y ()) ∈ U)
    (f : HolFunc U) (y : Y) (u : Unit) :
    holSection t ht f y u = holEval _ (ht y) f := rfl

lemma holSection_X (t : R.Sections) (ht : ∀ y, value (t y ()) ∈ U) :
    holSection t ht (X U) = t :=
  holPull_X (.topId R) t ht

lemma holSection_algebraMap (t : R.Sections) (ht : ∀ y, value (t y ()) ∈ U) (c : ℂ) :
    holSection t ht (algebraMap ℂ _ c) = R.holScalar c :=
  holPull_algebraMap (.topId R) t ht c

end HolFunc

variable [∀ z : Z, Algebra ℂ (P z)] [∀ z : Z, HolRing (P z)] [P.IsHol]

lemma RingSh.Map.IsHol.holScalar {ρ : RingSh.Map (TopSite.map i) R P} (h : ρ.IsHol) :
    ρ.sections.comp R.holScalar = P.holScalar := by
  ext; exact (h _).commutes _

lemma HolFunc.holPull_eq (hρ : ρ.IsHol) (t : R.Sections)
    (ht : ∀ z, value (t (i z) ()) ∈ U) (t' : P.Sections)
    (ht' : ∀ z, value (t' z ()) ∈ U) (he : ρ.sections t = t') :
    holPull ρ t ht = holSection t' ht' := by
  subst t'
  ext f z
  exact map_holEval f (ofIsHom _ (hρ z)) _ _ (ht z) (ht' z) rfl

end

/-! ### Affine scalars -/

open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] {A : Type} [CommRing A]
variable {X : Scheme.{0}} {π : X ⟶ Sp k} {f : X ⟶ Sp A} {s : (Sp k).pt ℂ}

namespace QC

lemma anUnit_liesOver (π : X ⟶ Sp k) (s : (Sp k).pt ℂ) :
    (π.anUnit s).LiesOver s.toRingHom π.spSections (π.ASheaf s).holScalar := by
  apply RingSh.Map.liesOver_of_stalk
  intro x a
  have h := π.anRaw_base x (Sp.raw a)
  rw [Sp.eval_raw] at h
  exact h

variable {Z : Type} [TopologicalSpace Z] {R : RingSh (TopSite Z)}
variable {i : C(Z, π.An s)} (ρ : RingSh.Map (TopSite.map i) (π.ASheaf s) R)

lemma absolute_liesOver :
    (ρ.topComp (π.anUnit s)).LiesOver s.toRingHom π.spSections
      (ρ.sections.comp (π.ASheaf s).holScalar) := by
  apply RingSh.Map.liesOver_of_stalk
  intro z a
  exact congrArg (ρ z) ((anUnit_liesOver π s).stalk (i z) a)

/-- Analytic section from an affine function. -/
def anSections (π : X ⟶ Sp k) (s : (Sp k).pt ℂ) (f : X ⟶ Sp A) :
    A →+* (π.ASheaf s).Sections :=
  (π.anUnit s).sections.comp f.spSections

lemma value_anSections (f : X ⟶ Sp A) (t : A) (x : π.An s) (u : Unit) :
    value (anSections π s f t x u) = x.val.eval (f.spCoord t) :=
  π.value_anRaw x (f.spCoord t)

lemma anSections_base {g : k →+* A} (h : f ≫ Sp.map g = π)
    (s : (Sp k).pt ℂ) (c : k) :
    anSections π s f (g c) = (π.ASheaf s).holScalar (s.toRingHom c) := by
  have e := f.spSections_comp_map g
  rw [h] at e
  rw [← (anUnit_liesOver π s).sections, e]
  rfl

/-- Opens over the disk. -/
def diskOpens (π : X ⟶ Sp k) (s : (Sp k).pt ℂ) (f : X ⟶ Sp A)
    (t : A) (U : Opens ℂ) : Opens (π.An s) :=
  ⟨{x | x.val.eval (f.spCoord t) ∈ U}, U.isOpen.preimage
    (continuous_iff_continuousAt.mpr fun _ =>
      (Scheme.pt.continuousAt_eval (f.regAt_spCoord t _)).comp continuousAt_subtype_val)⟩

lemma mem_diskOpens (f : X ⟶ Sp A) (t : A) (x : π.An s) :
    x ∈ diskOpens π s f t U ↔ x.val.eval (f.spCoord t) ∈ U := .rfl

variable {t : A}

lemma value_anSections_mem {x : π.An s} (hx : x ∈ diskOpens π s f t U) :
    value (anSections π s f t x ()) ∈ U := by
  rw [value_anSections]; exact hx

/-- Analytic scalars from functions on the disk. -/
def diskSections (hi : ∀ z, i z ∈ diskOpens π s f t U) :
    HolFunc U →+* R.Sections :=
  HolFunc.holPull ρ (anSections π s f t) (fun z => value_anSections_mem (hi z))

lemma diskSections_apply (hi : ∀ z, i z ∈ diskOpens π s f t U)
    (b : HolFunc U) (z : Z) (u : Unit) :
    diskSections ρ hi b z u = ρ z (HolFunc.holEval _ (value_anSections_mem (hi z)) b) := rfl

lemma diskSections_eq
    [∀ z : Z, Algebra ℂ (R z)] [∀ z : Z, HolRing (R z)] [R.IsHol]
    (hρ : ρ.IsHol)
    (hi : ∀ z, i z ∈ diskOpens π s f t U)
    (t' : R.Sections) (ht' : ∀ z, value (t' z ()) ∈ U)
    (he : ρ.sections (anSections π s f t) = t') :
    diskSections ρ hi = HolFunc.holSection t' ht' :=
  HolFunc.holPull_eq ρ hρ _ (fun z => value_anSections_mem (hi z)) _ ht' he

/-! ### Affine over a disk -/

/-- `A` presents an open subset of the affine line over `k`, containing
the analytic disk under the embedding `κ`, with restriction map `σ`.
Here `U` can actually be any open. -/
structure IsDiskMap (κ : k →+* ℂ) (g : k →+* A) (t : A) (σ : A →+* HolFunc U) : Prop where
  immersion : IsOpenImmersion (Sp.map (Polynomial.eval₂RingHom g t))
  map_base (c : k) : σ (g c) = algebraMap ℂ (HolFunc U) (κ c)
  map_coord : σ t = HolFunc.X U

lemma isDiskMap_poly (κ : k →+* ℂ) (U : Opens ℂ) :
    IsDiskMap κ Polynomial.C Polynomial.X (HolFunc.poly U κ) where
  immersion := by
    have e : Polynomial.eval₂RingHom (Polynomial.C (R := k)) Polynomial.X =
        RingHom.id _ := by ext <;> simp
    rw [e, Sp.map_id]
    infer_instance
  map_base := HolFunc.poly_C κ
  map_coord := HolFunc.poly_X κ

namespace IsDiskMap

variable {κ : k →+* ℂ} {g : k →+* A} {σ : A →+* HolFunc U}

lemma poly (h : IsDiskMap κ g t σ) :
    σ.comp (Polynomial.eval₂RingHom g t) = HolFunc.poly U κ := by
  ext <;> simp [h.map_base, h.map_coord]

lemma hom_ext (h : IsDiskMap κ g t σ) {B : Type} [CommRing B] {u v : A →+* B}
    (hb : ∀ c, u (g c) = v (g c)) (ht : u t = v t) : u = v := by
  let := h.immersion
  have he : Sp.map u = Sp.map v := by
    rw [← cancel_mono (Sp.map (Polynomial.eval₂RingHom g t)),
        ← Sp.map_comp, ← Sp.map_comp]
    congr 1
    ext <;> simp [hb, ht]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)

lemma liesOver {P : RingSh.{0,0} (TopSite Z)}
    (h : IsDiskMap s.toRingHom g t σ)
    (ρ : RingSh.Map (TopSite.map i) (π.ASheaf s) P)
    (hf : f ≫ Sp.map g = π) (hi : ∀ z, i z ∈ diskOpens π s f t U) :
    (ρ.topComp (π.anUnit s)).LiesOver σ f.spSections (diskSections ρ hi) := by
  apply h.hom_ext
  · intro c
    change ρ.sections (anSections π s f (g c)) = diskSections ρ hi (σ (g c))
    rw [anSections_base hf, h.map_base, diskSections, HolFunc.holPull_algebraMap]
  · rw [RingHom.comp_apply, RingHom.comp_apply, h.map_coord, diskSections,
        HolFunc.holPull_X]
    rfl

lemma _root_.OAI.NumberTheory.Transcendence.HolFunc.flat_poly (U : Opens ℂ) (κ : k →+* ℂ) :
    (HolFunc.poly U κ).Flat := by
  let := (HolFunc.poly U κ).toAlgebra
  have : Module.IsTorsionFree (Polynomial k) (HolFunc U) := {
    isSMulRegular _ hp := by
      intro x y h
      apply sub_eq_zero.mp
      refine HolFunc.poly_mul_eq_zero _ κ κ.injective hp.ne_zero ?_
      rw [mul_sub]
      exact sub_eq_zero.mpr h }
  exact (inferInstance : Module.Flat (Polynomial k) (HolFunc U))

lemma flat (h : IsDiskMap κ g t σ) : σ.Flat := by
  let := h.immersion
  let f := Sp.map σ
  let i := Sp.map (Polynomial.eval₂RingHom g t)
  have hi : Mono i := inferInstanceAs (Mono (Sp.map (Polynomial.eval₂RingHom g t)))
  have hf : Flat (f ≫ i) := by
    change Flat (Sp.map σ ≫ Sp.map (Polynomial.eval₂RingHom g t))
    rw [← Sp.map_comp, h.poly]
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (HolFunc.flat_poly U κ)
  let : IsIso (𝟙 (Sp (HolFunc U))) := IsIso.id _
  have sq : IsPullback (𝟙 (Sp (HolFunc U))) f (f ≫ i) i :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  let : MorphismProperty.IsStableUnderBaseChange (@Flat.{0}) := Flat.isStableUnderBaseChange
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp
    (MorphismProperty.of_isPullback (P := @Flat) sq hf)

end IsDiskMap

/-! ### Points of the disk -/

lemma _root_.OAI.NumberTheory.Transcendence.HolFunc.holAt (p : HolFunc U) (z : U) : HolAt p z :=
  ((holAt_of_analyticAt (p.analyticAt z)).comp regAt_subtype_val).congr
    (Eventually.of_forall fun w => p.fn_coe w)

lemma holAt_diskPt (σ : A →+* HolFunc U) (z : U) :
    HolAt (fun w => Sp.pt ((HolFunc.eval w).toRingHom.comp σ)) z :=
  Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun w a => (σ a).holAt w))

def diskPt (σ : A →+* HolFunc U) : C(U, (Sp A).pt ℂ) :=
  ⟨_, continuous_iff_continuousAt.mpr fun z => (holAt_diskPt σ z).continuousAt⟩

lemma diskPt_eval (σ : A →+* HolFunc U) (z : U) (a : A) :
    (diskPt σ z).toRingHom a = σ a z :=
  DFunLike.congr_fun (Sp.toRingHom_pt _) a

namespace IsDiskMap

variable {g : k →+* A} {σ : A →+* HolFunc U}

section
variable {κ : k →+* ℂ} (h : IsDiskMap κ g t σ)
include h

lemma diskPt_base (z : U) : (Sp.map g).pt (diskPt σ z) = Sp.pt κ := by
  rw [Sp.map_pt]
  congr 1
  exact RingHom.ext fun c => by rw [RingHom.comp_apply, diskPt_eval, h.map_base]; rfl

lemma diskPt_coord (z : U) : (diskPt σ z).toRingHom t = z := by
  rw [diskPt_eval, h.map_coord]
  rfl

lemma eq_diskPt_iff (x : (Sp A).pt ℂ) (hx : (Sp.map g).pt x = Sp.pt κ) (z : U) :
    x = diskPt σ z ↔ x.toRingHom t = z := by
  refine ⟨by rintro rfl; exact h.diskPt_coord _, fun e => ?_⟩
  have hb := congrArg Scheme.pt.toRingHom (hx.trans (h.diskPt_base z).symm)
  rw [Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at hb
  have he : x.toRingHom = (diskPt σ z).toRingHom :=
    h.hom_ext (DFunLike.congr_fun hb) (e.trans (h.diskPt_coord z).symm)
  rw [← Sp.pt_toRingHom x, he, Sp.pt_toRingHom]

lemma mem_range_diskPt (x : (Sp A).pt ℂ) (hx : (Sp.map g).pt x = Sp.pt κ) :
    x ∈ Set.range (diskPt σ) ↔ x.toRingHom t ∈ U := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [h.diskPt_coord]
    exact z.prop
  · exact fun ht => ⟨⟨_,ht⟩, ((h.eq_diskPt_iff x hx _).mpr rfl).symm⟩

lemma isEmbedding_diskPt : IsEmbedding (diskPt σ) := by
  apply IsEmbedding.of_comp (diskPt σ).continuous (Sp.continuous_toRingHom_apply A t)
  convert IsEmbedding.subtypeVal using 1
  exact funext h.diskPt_coord

end

variable (h : IsDiskMap s.toRingHom g t σ)

/-- Disk as an open set in the relative analytification. -/
def parametrization : C(U, (Sp.map g).An s) :=
  ⟨_, (diskPt σ).continuous.subtype_mk
    (fun z => (h.diskPt_base z).trans (Sp.pt_toRingHom _))⟩

lemma val_parametrization (z : U) : (h.parametrization z).val = diskPt σ z := rfl

lemma holAt_parametrization (z : U) : HolAt h.parametrization z :=
  regAt_subtype.mpr (holAt_diskPt σ z)

lemma coord_parametrization (z : U) : (h.parametrization z).val.toRingHom t = z :=
  h.diskPt_coord z

lemma mem_range_parametrization (x : (Sp.map g).An s) :
    x ∈ Set.range h.parametrization ↔ x.val.toRingHom t ∈ U := by
  rw [← h.mem_range_diskPt _ (x.prop.trans (Sp.pt_toRingHom _).symm)]
  exact exists_congr fun z => Subtype.ext_iff

lemma isOpenEmbedding_parametrization : IsOpenEmbedding h.parametrization where
  toIsEmbedding := IsEmbedding.of_comp h.parametrization.continuous continuous_subtype_val
    h.isEmbedding_diskPt
  isOpen_range := by
    rw [show Set.range h.parametrization = {x | x.val.toRingHom t ∈ U}
      from Set.ext h.mem_range_parametrization]
    exact U.isOpen.preimage ((Sp.continuous_toRingHom_apply A t).comp continuous_subtype_val)

lemma mem_diskOpens_parametrization (hf : f ≫ Sp.map g = π) (x : π.An s) :
    x ∈ diskOpens π s f t U ↔ f.an hf x ∈ Set.range h.parametrization := by
  rw [h.mem_range_parametrization, mem_diskOpens, f.eval_spCoord]
  rfl

include h

lemma mem_diskOpens_diskPt (hf : f ≫ Sp.map g = π) (x : π.An s) :
    x ∈ diskOpens π s f t U ↔ f.pt x.val ∈ Set.range (diskPt σ) := by
  rw [h.mem_diskOpens_parametrization hf]
  exact exists_congr fun z => Subtype.ext_iff

lemma mem_diskOpens_pt (hf : f ≫ Sp.map g = π) (x : X.pt ℂ) :
    (∃ y ∈ diskOpens π s f t U, y.val = x) ↔ f.pt x ∈ Set.range (diskPt σ) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h.mem_diskOpens_diskPt hf y).mp hy
  · rintro ⟨z, hz⟩
    have hx : π.pt x = s := by
      rw [← hf, Scheme.pt.pt_comp, ← hz, h.diskPt_base, Sp.pt_toRingHom]
    exact ⟨⟨x,hx⟩, (h.mem_diskOpens_diskPt hf _).mpr ⟨z, hz⟩, rfl⟩

end IsDiskMap

end QC

namespace HolFunc

section
variable (A) [Algebra (Polynomial k) A]
variable (κ : k →+* ℂ) (d : Polynomial k) [IsLocalization.Away d A]
variable (hd : ∀ z : U, d.eval₂ κ z ≠ 0)

/-- The polynomial restriction for principal opens. -/
def polyAway (hd : ∀ z : U, d.eval₂ κ z ≠ 0) : A →+* HolFunc U :=
  IsLocalization.Away.lift d (g := poly U κ)
    ((isUnit_iff _).mpr fun z => by rw [poly_apply]; exact hd z)

lemma polyAway_algebraMap (p : Polynomial k) :
    polyAway A κ d hd (algebraMap _ A p) = poly U κ p :=
  IsLocalization.Away.lift_eq d _ p

variable [Algebra k A] [IsScalarTower k (Polynomial k) A]

include d

lemma diskMap_away {σ : A →+* HolFunc U}
    (h₁ : ∀ c : k, σ (algebraMap _ _ c) = algebraMap ℂ (HolFunc U) (κ c))
    (h₂ : σ (algebraMap (Polynomial k) A Polynomial.X) = HolFunc.X U) :
    QC.IsDiskMap κ (algebraMap k A) (algebraMap (Polynomial k) A Polynomial.X) σ where
  immersion := by
    have e : Polynomial.eval₂RingHom (algebraMap k A)
        (algebraMap (Polynomial k) A Polynomial.X) = algebraMap _ _ := by
      ext
      · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, ← Polynomial.algebraMap_eq]
        exact IsScalarTower.algebraMap_apply k (Polynomial k) A _
      · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [e]
    exact IsOpenImmersion.of_isLocalization d
  map_base := h₁
  map_coord := h₂

lemma isDiskMap_polyAway :
    QC.IsDiskMap κ (algebraMap k A) (algebraMap (Polynomial k) A Polynomial.X)
      (polyAway A κ d hd) := by
  apply diskMap_away A κ d
  · intro c
    rw [IsScalarTower.algebraMap_apply k (Polynomial k) A,
      polyAway_algebraMap, Polynomial.algebraMap_eq, poly_C]
  · rw [polyAway_algebraMap, poly_X]

end
end HolFunc
end OAI.NumberTheory.Transcendence
