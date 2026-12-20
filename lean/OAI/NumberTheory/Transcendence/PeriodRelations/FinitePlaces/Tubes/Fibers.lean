module

public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Open and closed fibers at a natural number

Absolute fibers, for nearby cycles.
We use affine points criteria; e.g. either all affine points have p a unit
and then map canonically to the open base, or choose a point counterexample.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes

open CategoryTheory Limits AlgebraicGeometry

variable (p : ℕ) {X Y Z : Scheme.{0}}
variable {A B : Type} [CommRing A] [CommRing B]

/-- A region given by a predicate on test rings (e.g. p invertible). -/
abbrev Region := ∀ (R : Type) [CommRing R], Prop

def InRegion (r : Region) (X : Scheme.{0}) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A], X.pt A → r A

structure RegionMap (r : Region) (f : X ⟶ Y) : Prop where
  mem : InRegion r X
  bij ⦃A : Type⦄ [CommRing A] : r A → Function.Bijective (f.pt : X.pt A → _)

variable {r : Region} {W : Scheme.{0}} {f : X ⟶ Y}

lemma InRegion.of (g : Y ⟶ X) (h : InRegion r X) : InRegion r Y :=
  fun _ _ y => h (g.pt y)

namespace RegionMap

lemma mono (h : RegionMap r f) : Mono f :=
  f.mono_of_pt fun {_} _ x _ e => (h.bij (h.mem x)).injective e

lemma lifts (h : RegionMap r f) (g : Z ⟶ Y) (hz : InRegion r Z) :
    ∃ s, s ≫ f = g := by
  have := h.mono
  exact f.lifts_of_pt g fun z => (h.bij (hz z)).surjective _

def lift (h : RegionMap r f) (g : Z ⟶ Y) (hz : InRegion r Z) : Z ⟶ X := (h.lifts g hz).choose

@[reassoc]
lemma lift_comp (h : RegionMap r f) (g : Z ⟶ Y) (hz : InRegion r Z) :
    h.lift g hz ≫ f = g :=
  (h.lifts g hz).choose_spec

lemma pullback (h : RegionMap r f) {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y}
    (sq : IsPullback a b f g) : RegionMap r b where
  mem := h.mem.of a
  bij _ _ hr := ⟨fun {u} v e => sq.pt_ext ((h.bij hr).injective (by
    rw [sq.pt_comm, sq.pt_comm, e])) e, fun z => by
      obtain ⟨x, hx⟩ := (h.bij hr).surjective (g.pt z)
      exact ⟨_, sq.ptLift_snd x z hx⟩⟩

lemma isPullback (h : RegionMap r f) {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y}
    (k : RegionMap r b) (sq : a ≫ f = b ≫ g) : IsPullback a b f g := by
  have := h.mono
  have := k.mono
  refine IsPullback.of_pt sq (fun _ e => b.pt_injective e) ?_
  intro _ _ x z w
  obtain ⟨v, rfl⟩ := (k.bij (h.mem x)).surjective z
  refine ⟨v, f.pt_injective ?_, rfl⟩
  rw [w, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, sq]

end RegionMap

structure Zone where
  r : Region
  source : Scheme.{0}
  arrow : source ⟶ Sp ℤ
  prop : RegionMap r arrow
  aff : IsAffineHom arrow

namespace Zone

attribute [instance] aff

variable (z : Zone)

def structureMap (X : Scheme.{0}) : X ⟶ Sp ℤ :=
  X.toSpecΓ ≫ Sp.map (Int.castRingHom _)

def on (X : Scheme.{0}) : Scheme.{0} := pullback z.arrow (structureMap X)

def incl (X : Scheme.{0}) : z.on X ⟶ X := pullback.snd ..

lemma region (X : Scheme.{0}) : RegionMap z.r (z.incl X) :=
  z.prop.pullback (.of_hasPullback ..)

lemma mem (X : Scheme.{0}) : InRegion z.r (z.on X) := (z.region X).mem

instance (X : Scheme.{0}) : Mono (z.incl X) := (z.region X).mono

lemma prop_incl {P : MorphismProperty Scheme.{0}} [P.IsStableUnderBaseChange]
    (h : P z.arrow) : P (z.incl X) :=
  MorphismProperty.of_isPullback (.of_hasPullback ..) h

instance : IsAffineHom (z.incl X) :=
  z.prop_incl (P := @IsAffineHom) z.aff

instance [IsAffine X] : IsAffine (z.on X) :=
  isAffine_of_isAffineHom (z.incl X)

def lift (g : Y ⟶ X) (h : InRegion z.r Y) : Y ⟶ z.on X := (z.region X).lift g h

@[reassoc (attr := simp)]
lemma lift_incl (g : Y ⟶ X) (h : InRegion z.r Y) : z.lift g h ≫ z.incl X = g :=
  (z.region X).lift_comp g h

/-- Restrict a map to a region on both sides. -/
def map (f : X ⟶ Y) : z.on X ⟶ z.on Y := z.lift (z.incl X ≫ f) (z.mem X)

@[reassoc (attr := simp)]
lemma map_incl (f : X ⟶ Y) : z.map f ≫ z.incl Y = z.incl X ≫ f :=
  z.lift_incl ..

lemma sq (f : X ⟶ Y) : IsPullback (z.map f) (z.incl X) (z.incl Y) f :=
  (z.region Y).isPullback (z.region X) (z.map_incl f)

@[simp] lemma map_id : z.map (𝟙 X) = 𝟙 _ := by
  simp [← cancel_mono (z.incl X)]

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : z.map (f ≫ g) = z.map f ≫ z.map g := by
  rw [← cancel_mono (z.incl Z)]
  simp

lemma prop_map {P : MorphismProperty Scheme.{0}} [P.IsStableUnderBaseChange] (h : P f) :
    P (z.map f) :=
  MorphismProperty.of_isPullback (z.sq f).flip h

instance [IsOpenImmersion f] : IsOpenImmersion (z.map f) :=
  z.prop_map (P := @IsOpenImmersion) ‹_›

lemma pullback {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y}
    (h : IsPullback a b f g) :
    IsPullback (z.map a) (z.map b) (z.map f) (z.map g) := by
  refine IsPullback.of_right ?_
    (by rw [← map_comp, ← map_comp, h.w]) (z.sq f).flip
  rw [map_incl, map_incl]
  exact (z.sq b).flip.paste_horiz h

lemma iso_of_pt (h : ∀ {A : Type} [CommRing A], z.r A →
    Function.Bijective (f.pt : X.pt A → _)) : IsIso (z.map f) := by
  apply Scheme.Hom.isIso_of_pt
  intro A _
  refine ⟨?_, ?_⟩
  · intro x y e
    apply (z.incl X).pt_injective
    apply (h (z.mem X x)).injective
    rw [← (z.sq f).pt_comm, ← (z.sq f).pt_comm, e]
  · intro y
    obtain ⟨x, hx⟩ := (h (z.mem Y y)).surjective ((z.incl Y).pt y)
    exact ⟨_, (z.sq f).ptLift_fst _ _ hx.symm⟩

lemma iso_incl (h : InRegion z.r X) : IsIso (z.incl X) := by
  apply Scheme.Hom.isIso_of_pt
  intro A _
  exact ⟨(z.incl X).pt_injective, fun x => ((z.region X).bij (h x)).surjective x⟩

lemma iso_lift (h : RegionMap z.r f) : IsIso (z.lift f h.mem) := by
  refine ⟨h.lift (z.incl Y) (z.mem Y), ?_, ?_⟩
  · have := h.mono
    rw [← cancel_mono f, Category.assoc, h.lift_comp, lift_incl, Category.id_comp]
  · rw [← cancel_mono (z.incl Y), Category.assoc, lift_incl, h.lift_comp, Category.id_comp]

end Zone

def Low (p : ℕ) : Region := fun R _ => (p : R) = 0
def High (p : ℕ) : Region := fun R _ => IsUnit (p : R)

lemma low_sp (h : (p : A) = 0) : InRegion (Low p) (Sp A) := by
  intro B _ x
  simpa [Low] using congrArg x.toRingHom h

lemma high_sp (h : IsUnit (p : A)) : InRegion (High p) (Sp A) := by
  intro B _ x
  simpa [High] using h.map x.toRingHom

lemma low_map_quot :
    RegionMap (Low p) (Sp.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) where
  mem := low_sp p (by
    rw [← map_natCast (Ideal.Quotient.mk _) p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  bij B _ h := by
    refine ⟨?_, fun y => ?_⟩
    · have : IsClosedImmersion (Sp.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) :=
        IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
      apply Scheme.Hom.pt_injective
    · refine ⟨Sp.pt (Ideal.Quotient.lift _ y.toRingHom ?_), ?_⟩
      · change _ ≤ RingHom.ker _
        change (p : B) = 0 at h
        simp [Ideal.span_le, h]
      · simp
        exact Sp.pt_toRingHom y

lemma high_map_loc [Algebra A B] [IsLocalization.Away (p : A) B] :
    RegionMap (High p) (Sp.map (algebraMap A B)) where
  mem := high_sp p (by simpa using IsLocalization.Away.algebraMap_isUnit (p : A) (S := B))
  bij D _ h := by
    refine ⟨?_, fun y => ?_⟩
    · have : IsOpenImmersion (Sp.map (algebraMap A B)) := by
        exact IsOpenImmersion.of_isLocalization (p : A)
      exact (Sp.map _).pt_injective
    · refine ⟨Sp.pt (IsLocalization.Away.lift (p : A)
        (show IsUnit (y.toRingHom _) from by simpa [High] using h)), ?_⟩
      rw [Sp.map_pt, Sp.toRingHom_pt]
      refine Eq.trans ?_ (Sp.pt_toRingHom y)
      congr 1
      ext x
      simp

/-- Absolute closed fiber cut out by p. -/
def low : Zone where
  r := Low p
  source := Sp _
  arrow := Sp.map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))
  prop := low_map_quot p
  aff := by infer_instance

/-- Absolute open fiber, inverting p. -/
def high : Zone where
  r := High p
  source := Sp (Localization.Away (p : ℤ))
  arrow := Sp.map (algebraMap _ _)
  prop := high_map_loc p
  aff := by infer_instance

instance : IsOpenImmersion ((high p).incl X) :=
  Zone.prop_incl _ (P := @IsOpenImmersion)
    (IsOpenImmersion.of_isLocalization (p : ℤ))

instance : IsClosedImmersion ((low p).incl X) :=
  Zone.prop_incl _ (P := @IsClosedImmersion)
    (IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective)

/-- Unit at each point of the open fiber. -/
lemma high_unit (x : ((high p).on X).pt A) : IsUnit (p : A) := (high p).mem X x

lemma low_zero (x : ((low p).on X).pt A) : (p : A) = 0 := (low p).mem X x

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
