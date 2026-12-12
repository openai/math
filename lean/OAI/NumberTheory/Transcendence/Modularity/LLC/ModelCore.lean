module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelJLine
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelVolDVR
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelMark
public import OAI.NumberTheory.Transcendence.Modularity.EC.WeilDef
public import OAI.NumberTheory.Transcendence.Modularity.EC.Iso

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

/-- Isomorphism of marked elliptic curves. See end of file for more API. -/
@[ext]
structure Mark.Iso {n : ℕ} {R : Type} [CommRing R] (α β : Mark n R) where
  iso : α.E.Iso β.E
  pt_mark (v) : iso.pt (α.mark v) = β.mark v

abbrev GLMark (m : Lvl) := GL (Fin 2) (ZMod m)

variable {m n l : Lvl} {q : Nat.Primes}

/-- Reduction. -/
def GLMark.red (h : m ≤ n) : GLMark n →* GLMark m :=
  Matrix.GeneralLinearGroup.map (ZMod.castHom h _)

namespace GLMark

lemma red_val (h : m ≤ n) (g : GLMark n) (i j) :
    (red h g).val i j = (g.val i j).cast := rfl

@[simp] lemma red_refl (g : GLMark m) : red le_rfl g = g := by
  ext
  simp [red_val]

@[simp] lemma red_red (h : m ≤ n) (k : l ≤ m) (g : GLMark n) :
    red k (red h g) = red (k.trans h) g := by
  ext i j
  exact RingHom.congr_fun (Subsingleton.elim ((ZMod.castHom (Lvl.dvd_iff_le.mpr k) (ZMod l)).comp
    (ZMod.castHom h (ZMod m))) (ZMod.castHom (k.trans h) (ZMod l))) (g.val i j)

@[simp] lemma det_red (h : m ≤ n) (g : GLMark n) :
    (red h g).det = ZMod.unitsMap h g.det :=
  Matrix.GeneralLinearGroup.map_det (ZMod.castHom h (ZMod m)) g

end GLMark

/-- Lift the determinant diagonally. -/
def diagDeck (m : Lvl) : (ZMod m)ˣ →* GLMark m := Units.map
  { toFun := fun a => !![a,0;0,1]
    map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
    map_mul' := by intros; simp }

lemma diagDeck_val (a : (ZMod m)ˣ) :
    (diagDeck m a).val = !![a.val,0;0,1] := rfl

@[simp] lemma diagDeck_det (a : (ZMod m)ˣ) :
    (diagDeck m a).det = a := by
  ext
  change (diagDeck m a).val.det = _
  simp [diagDeck_val]

@[simp] lemma red_diagDeck (h : m ≤ n) (a : (ZMod n)ˣ) :
    GLMark.red h (diagDeck n a) = diagDeck m (ZMod.unitsMap h a) := by
  ext i j
  rw [GLMark.red_val, diagDeck_val, diagDeck_val]
  change ZMod.castHom h (ZMod m) _ = _
  fin_cases i <;> fin_cases j <;> simp
  · rfl
  · exact map_one (ZMod.castHom h (ZMod m))

namespace ModelSpec

structure Stage (m : Lvl) where
  X : Scheme.{0}
  jm : X ⟶ POne
  volume : X ⟶ Sp (Cyclo m)
  models : ∀ {R : Type} [CommRing R], X.pt R → Mark m R → Prop

structure Family where
  stage : ∀ m : Lvl, Stage m
  deck : ∀ {m n : Lvl}, m ≤ n → GLMark m → ((stage n).X ⟶ (stage m).X)

def Stage.vol (D : Stage m) {R : Type} [CommRing R] (x : D.X.pt R) : Vol m R :=
  Vol.ofPt (D.volume.pt x)

/-- Good residue test base. -/
structure Base (q : Nat.Primes) {R k : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field k] (r : R →+* k) : Prop where
  uniformizer : IsLocalRing.maximalIdeal R = Ideal.span {((q : ℕ) : R)}
  surjective : Function.Surjective r

structure Local (D : Stage m) (q : Nat.Primes)
    {R k : Type} [CommRing R] [Field k] (r : R →+* k) : Prop where
  normal (x : Fiber D.X R) : IsDomain ((Fiber D.X R).Os x) ∧ IsIntegrallyClosed ((Fiber D.X R).Os x)
  regular {x : D.X.pt k} {α} : D.models x α →
    IsRegularLocalRing ((Fiber D.X R).Os (Fiber.point x r).support)
  smooth {x : D.X.pt k} {α} : D.models x α →
    (m.depth q = 0 ∨ ∃ P : α.E.Pt, P ≠ 0 ∧ (q : ℕ) • P = 0) →
    (Fiber.xmap R D.volume).SmoothAt (Fiber.point x r).support

/-- Basic properties of moduli interpretation. -/
structure Laws (D : Stage m) : Prop where
  finite : IsFinite D.jm
  flat : Flat D.jm
  normal (x : D.X) : IsDomain (D.X.Os x) ∧ IsIntegrallyClosed (D.X.Os x)
  good {R : Type} [CommRing R] {x : D.X.pt R} {α} : D.models x α → m.Good R
  fin {R : Type} [CommRing R] {x : D.X.pt R} {α} : D.models x α →
    D.jm.pt x = POne.fin α.E.j
  exists_mark {R : Type} [CommRing R] [Nontrivial R] (h : m.Good R)
    (x : D.X.pt R) {j} : D.jm.pt x = POne.fin j → ∃ α, D.models x α
  map {R S : Type} [CommRing R] [CommRing S] {x : D.X.pt R} {α} : D.models x α →
    ∀ f : R →+* S, D.models (x.map f) (α.map f)
  unique {R : Type} [CommRing R] {x y : D.X.pt R} {α} : D.models x α → D.models y α → x = y
  iso {R : Type} [CommRing R] {x : D.X.pt R} {α β} : D.models x α → α.Iso β → D.models x β
  iso_unique {R : Type} [CommRing R] {x : D.X.pt R} {α β} : D.models x α → D.models x β →
    Nonempty (Unique (α.Iso β))
  onto {K : Type} [Field K] {x : D.X.pt K} {α} : D.models x α → α.Onto
  full {R : Type} [CommRing R] {x : D.X.pt R} {α} : D.models x α → IsUnit ((m : ℕ) : R) → α.Full
  weil {K : Type} [Field K] {x : D.X.pt K} {α} : D.models x α → Transcendental ℤ α.E.j →
    (D.vol x).val = (α.E.weil m (α.mark (Vec.e 0)) (α.mark (Vec.e 1))).val
  special {q : Nat.Primes} {R k : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field k] [IsAlgClosed k] {r : R →+* k} :
    Base q r → Safe q m → Local D q r

structure FamilyLaws (D : Family) : Prop where
  laws (m : Lvl) : Laws (D.stage m)
  deck_jm {m n : Lvl} (h : m ≤ n) (g) : D.deck h g ≫ (D.stage m).jm = (D.stage n).jm
  deck_volume {m n : Lvl} (h : m ≤ n) (g) :
    D.deck h g ≫ (D.stage m).volume = (D.stage n).volume ≫ Vol.power h g.det
  deck_self (m : Lvl) : D.deck (le_refl m) 1 = 𝟙 _
  deck_comp {m n l : Lvl} (h : m ≤ n) (g) (k : l ≤ m) (g') :
    D.deck h g ≫ D.deck k g' = D.deck (k.trans h) (GLMark.red k g * g')
  deck_surjective {m n : Lvl} (h : m ≤ n) (g) : Surjective (D.deck h g)
  model_deck {m n : Lvl} {R : Type} [CommRing R] {x : (D.stage n).X.pt R} {α} :
    (D.stage n).models x α → ∀ (h : m ≤ n) (g), m.Good R →
    (D.stage m).models ((D.deck h g).pt x) ((α.restrict (Lvl.dvd_iff_le.mpr h)).change g)
  deck_etale {q : Nat.Primes} {R k : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field k] [IsAlgClosed k] {r : R →+* k} (b : Base q r)
    {m n : Lvl} (h : m ≤ n) (g) (hm : Safe q m) (eq : m.depth q = n.depth q)
    {x : (D.stage n).X.pt k} {α} :
    (D.stage n).models x α → (Fiber.xmap R (D.deck h g)).EtaleAt (Fiber.point x r).support

/-- Positive assertions supplied by the actual models (not empty fallback). -/
structure Full (D : Stage m) : Prop where
  nonempty : Nonempty D.X
  of_full {R : Type} [CommRing R] (hu : IsUnit ((m : ℕ) : R)) {α : Mark m R} :
    α.Full → ∃ x, D.models x α
  of_onto {K : Type} [Field K] [IsAlgClosed K] (h : m.Good K) {α : Mark m K} :
    α.Onto → ∃ x, D.models x α

end ModelSpec
open ModelSpec

/-- Assembly node: existence of the full-level modular curves. -/
class Model : Prop where
  exists_family : ∃ D : Family, FamilyLaws D ∧ ∀ m, Full (D.stage m)

namespace ModelSpec
open CategoryTheory.Limits

private def voidFamily : Family where
  stage _ :=
    { X := ⊥_ _
      jm := initial.to _
      volume := initial.to _
      models := fun _ _ => False }
  deck := fun _ _ => 𝟙 (⊥_ _)

private instance (m : Lvl) : IsEmpty (voidFamily.stage m).X :=
  initial_isEmpty

private lemma laws_void (m : Lvl) : Laws (voidFamily.stage m) where
  finite := inferInstance
  flat := inferInstance
  normal x := isEmptyElim x
  good := False.elim
  fin := False.elim
  exists_mark _ x := isEmptyElim (x.hom Classical.ofNonempty)
  map := False.elim
  unique := False.elim
  iso := False.elim
  iso_unique := False.elim
  onto := False.elim
  full := False.elim
  weil := False.elim
  special _ _ :=
    { normal := fun x => isEmptyElim (Fiber.fst _ _ x)
      regular := False.elim
      smooth := False.elim }

private lemma familyLaws_void : FamilyLaws voidFamily where
  laws := laws_void
  deck_jm _ _ := initial.hom_ext _ _
  deck_volume _ _ := initial.hom_ext _ _
  deck_self _ := rfl
  deck_comp _ _ _ _ := initial.hom_ext _ _
  deck_surjective _ _ := ⟨fun x => isEmptyElim x⟩
  model_deck := False.elim
  deck_etale := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact False.elim

private theorem exists_laws :
    ∃ D : Family, FamilyLaws D ∧ (Model → ∀ m, Full (D.stage m)) := by
  by_cases h : Model
  · obtain ⟨D,hD,hD'⟩ := h.exists_family
    exact ⟨D,hD,fun _ => hD'⟩
  · exact ⟨voidFamily,familyLaws_void,fun H => (h H).elim⟩

opaque witness : {D : Family // FamilyLaws D ∧ (Model → ∀ m, Full (D.stage m))} :=
  ⟨exists_laws.choose, exists_laws.choose_spec⟩

private lemma laws (m) : Laws (witness.val.stage m) :=
  witness.property.1.laws m

private lemma full (m) [Model] : Full (witness.val.stage m) :=
  witness.property.2 ‹_› m

end ModelSpec

/-- The compactified modular curve of full level m. -/
def X (m : Lvl) : Scheme.{0} := (witness.val.stage m).X

/-- j-map. -/
def jm (m : Lvl) : X m ⟶ POne := (witness.val.stage m).jm

/-- Volume map. -/
def volume (m : Lvl) : X m ⟶ Sp (Cyclo m) := (witness.val.stage m).volume

/-- Interior (elliptic locus). -/
def Y (m : Lvl) : (X m).Opens := jm m ⁻¹ᵁ POne.aff

/-- Level transition followed by deck action. -/
def deck (h : m ≤ n) (g : GLMark m) : X n ⟶ X m := witness.val.deck h g

/-- Just level transition. -/
abbrev fallback (h : m ≤ n) : X n ⟶ X m := deck h 1

variable {R S : Type} [CommRing R] [CommRing S]

/-- The marking α represents x. -/
def Models (x : (X m).pt R) (α : Mark m R) : Prop := (witness.val.stage m).models x α

def vol (x : (X m).pt R) : Vol m R := Vol.ofPt ((volume m).pt x)

@[simp] lemma pt_vol (x : (X m).pt R) : (vol x).pt = (volume m).pt x := Vol.pt_ofPt _

@[simp] lemma vol_map (x : (X m).pt R) (f : R →+* S) : vol (x.map f) = (vol x).map f := by
  simp [vol]

section
variable (m : Lvl)

instance : IsFinite (jm m) := (laws m).finite
instance : Flat (jm m) := (laws m).flat

instance : IsProper (toZ (X m)) := by
  rw [← comp_toZ (jm m)]
  infer_instance

instance : Flat (toZ (X m)) := by
  rw [← comp_toZ (jm m)]
  infer_instance

instance : Scheme.IsSeparated (X m) where
  isSeparated_terminal_from := by
    rw [← CategoryTheory.Limits.terminal.comp_from (toZ (X m))]
    infer_instance

instance : IsProper (volume m) := by
  refine (IsProper.comp_iff (g := toZ _)).mp ?_
  rw [comp_toZ]
  infer_instance

instance : Flat (volume m) := Vol.flat _

instance : AlgebraicGeometry.IsNoetherian (X m) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (toZ _)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (toZ _)

instance [IsNoetherianRing R] : AlgebraicGeometry.IsNoetherian (Fiber (X m) R) where

instance (x : X m) : IsDomain ((X m).Os x) := ((laws m).normal x).1
instance (x : X m) : IsIntegrallyClosed ((X m).Os x) := ((laws m).normal x).2

instance : AlgebraicGeometry.IsReduced (X m) :=
  @isReduced_of_isReduced_stalk _ (fun x => (inferInstance : _root_.IsReduced ((X m).Os x)))

instance [Model] : Nonempty (X m) := (full m).nonempty

instance [Model] : Surjective (jm m) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (toZ POne)
  exact Vol.surjective_flat_proper _

instance [Model] : Surjective (volume m) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (toZ (Sp (Cyclo m)))
  exact Vol.surjective_flat_proper _

lemma isAffineOpen_Y : IsAffineOpen (Y m) :=
  POne.isAffineOpen_aff.preimage (jm m)

lemma dense_Y : Dense (Y m : Set (X m)) := dense_preimage_chart (jm m) 0

variable (R) in
lemma dense_Y_base [IsDomain R] : Dense ((Fiber.fst (X m) R) ⁻¹' (Y m : Set (X m))) :=
  denseBase (jm m)

instance [Algebra ℚ R] : Smooth (Fiber.snd (X m) R) :=
  MorphismProperty.of_isPullback (P := @Smooth)
    (Fiber.isPullback_bmap _ (algebraMap ℚ R))
    (smooth_generic (jm m) (laws m).normal)

lemma rdim_X [Algebra ℚ R] (x : Fiber (X m) R) : (Fiber.snd _ _).rdim x = 1 :=
  rdim_generic (jm m) x

instance [IsRegularRing R] [Algebra ℚ R] (x : Fiber (X m) R) :
    IsRegularLocalRing ((Fiber (X m) R).Os x) := by
  have := regular_Sp (Fiber.snd _ _ x)
  exact ((Fiber.snd _ _).smoothAt x).regular

instance [IsRegularRing R] [Algebra ℚ R] :
    AlgebraicGeometry.IsReduced (Fiber (X m) R) :=
  @isReduced_of_isReduced_stalk _
    (fun x => by
      have := IsRegularLocalRing.isDomain ((Fiber (X m) R).Os x)
      exact (inferInstance : _root_.IsReduced ((Fiber (X m) R).Os x)))

end

@[reassoc (attr := simp)] lemma deck_jm (h : m ≤ n) (g) :
    deck h g ≫ jm m = jm n :=
  witness.property.1.deck_jm h g

@[reassoc] lemma deck_volume (h : m ≤ n) (g) :
    deck h g ≫ volume m = volume n ≫ Vol.power h g.det :=
  witness.property.1.deck_volume h g

lemma vol_deck (h : m ≤ n) (g) (x : (X n).pt R) :
    vol ((deck h g).pt x) = g.det • (vol x).reduce h := by
  rw [vol, ← Scheme.pt.pt_comp, deck_volume, Scheme.pt.pt_comp, Vol.ofPt_power]
  rfl

@[simp] lemma deck_self (m : Lvl) : deck (le_refl m) 1 = 𝟙 _ :=
  witness.property.1.deck_self m

@[reassoc] lemma deck_comp (h : m ≤ n) (g) (k : l ≤ m) (g') :
    deck h g ≫ deck k g' = deck (k.trans h) (GLMark.red k g * g') :=
  witness.property.1.deck_comp ..

@[simp] lemma fallback_self (m : Lvl) : fallback (le_refl m) = 𝟙 _ := deck_self _

@[reassoc] lemma fallback_comp (h : m ≤ n) (k : l ≤ m) :
    fallback h ≫ fallback k = fallback (k.trans h) := by
  simp [fallback, deck_comp]

@[simp] lemma deck_preimage (h : m ≤ n) (g) :
    deck h g ⁻¹ᵁ Y m = Y n := by
  rw [Y, ← Scheme.Hom.comp_preimage, deck_jm, Y]

instance (h : m ≤ n) (g) : Surjective (deck h g) :=
  witness.property.1.deck_surjective h g

instance (h : m ≤ n) (g) : IsFinite (deck h g) := by
  have : IsFinite (deck h g ≫ jm m) := by rw [deck_jm]; infer_instance
  exact .of_comp _ (jm _)

instance (g : GLMark m) : IsIso (deck le_rfl g) :=
  ⟨⟨deck le_rfl g⁻¹, by simp [deck_comp], by simp [deck_comp]⟩⟩

namespace Models

variable {x y : (X m).pt R} {α β : Mark m R}

lemma good (h : Models x α) : m.Good R :=
  (laws m).good h

lemma jm_pt (h : Models x α) : (jm m).pt x = POne.fin α.E.j :=
  (laws m).fin h

lemma interior [IsLocalRing R] (h : Models x α) : x.support ∈ Y m := by
  change jm m x.support ∈ POne.aff
  rw [← Scheme.pt.support_pt, h.jm_pt]
  exact POne.fin_support _

lemma exists_of_fin [Nontrivial R] (h : m.Good R) (x : (X m).pt R) {j}
    (hx : (jm m).pt x = POne.fin j) : ∃ α, Models x α :=
  (laws m).exists_mark h x hx

lemma exists_of_interior [IsLocalRing R] (h : m.Good R) (hx : x.support ∈ Y m) :
    ∃ α, Models x α :=
  let ⟨_,hj⟩ := (POne.support_mem ((jm m).pt x)).mp hx
  exists_of_fin h x hj

lemma exists_iff [IsLocalRing R] : (∃ α, Models x α) ↔ m.Good R ∧ x.support ∈ Y m :=
  ⟨fun ⟨_,h⟩ => ⟨h.good,h.interior⟩, fun h => exists_of_interior h.1 h.2⟩

lemma map (h : Models x α) (f : R →+* S) : Models (x.map f) (α.map f) :=
  (laws m).map h f

lemma unique (h : Models x α) (h' : Models y α) : x = y :=
  (laws m).unique h h'

lemma iso (h : Models x α) (e : α.Iso β) : Models x β :=
  (laws m).iso h e

@[implicit_reducible]
def isoUnique (h : Models x α) (h' : Models x β) : Unique (α.Iso β) :=
  Classical.choice ((witness.property.1.laws m).iso_unique h h')

def toIso (h : Models x α) (h' : Models x β) : α.Iso β :=
  (h.isoUnique h').default

lemma eq_iff (h : Models x α) (h' : Models y β) : x = y ↔ Nonempty (α.Iso β) :=
  ⟨by rintro rfl; exact ⟨h.toIso h'⟩, fun ⟨e⟩ => (h.iso e).unique h'⟩

lemma subsingleton_iso (h : Models x α) (β : Mark m R) : Subsingleton (α.Iso β) := by
  constructor
  intro i j
  let := h.isoUnique (h.iso i)
  exact Subsingleton.elim ..

lemma full (h : Models x α) (hu : IsUnit ((m : ℕ) : R)) : α.Full :=
  (laws m).full h hu

lemma of_full [Model] (hu : IsUnit ((m : ℕ) : R)) (h : α.Full) : ∃ x, Models x α :=
  (ModelSpec.full m).of_full hu h

lemma deck (h : Models x α) (le : l ≤ m) (g) (hl : l.Good R) :
    Models ((LLC.deck le g).pt x)
      ((α.restrict (Lvl.dvd_iff_le.mpr le)).change g) :=
  witness.property.1.model_deck h le g hl

lemma restrict (h : Models x α) (le : l ≤ m) (hl : l.Good R) :
    Models ((fallback le).pt x) (α.restrict (Lvl.dvd_iff_le.mpr le)) := by
  simpa using h.deck le 1 hl

lemma change (h : Models x α) (g : GLMark m) :
    Models ((LLC.deck le_rfl g).pt x) (α.change g) := by
  simpa using h.deck le_rfl g h.good

section
variable [Algebra ℚ R]

private lemma level_unit : IsUnit ((m : ℕ) : R) := by
  simpa using (isUnit_iff_ne_zero.mpr ((Nat.cast_ne_zero (R := ℚ)).mpr m.ne)).map (algebraMap ℚ R)

lemma full_rat (h : Models x α) : α.Full :=
  h.full level_unit

lemma of_full_rat [Model] (h : α.Full) : ∃ x, Models x α :=
  of_full level_unit h

end

section
variable {K : Type} [Field K] {x : (X m).pt K} {α : Mark m K}

lemma onto (h : Models x α) : α.Onto :=
  (laws m).onto h

lemma of_onto [Model] [IsAlgClosed K] (h : m.Good K) (hα : α.Onto) :
    ∃ x, Models x α :=
  (ModelSpec.full m).of_onto h hα

lemma vol_eq (h : Models x α) (ht : Transcendental ℤ α.E.j) :
    (vol x).val = (α.E.weil m (α.mark (Vec.e 0)) (α.mark (Vec.e 1))).val :=
  (laws m).weil h ht

lemma generic (h : Models x α) : Transcendental ℤ α.E.j ↔ IsMax x.support := by
  rw [← Order.coheight_eq_zero, ← coheight_map (jm m), ← Scheme.pt.support_pt,
    h.jm_pt, POne.coheight_zero, POne.fin_generic]

lemma of_generic (hx : IsMax x.support) : CharZero K ∧ ∃ α, Models x α := by
  rw [← Order.coheight_eq_zero, ← coheight_map (jm m), POne.coheight_zero,
    ← Scheme.pt.support_pt] at hx
  have := POne.charZero_of_generic _ hx
  exact ⟨this, exists_of_interior (Lvl.good_rat m K)
    (show ((jm _).pt x).support ∈ POne.aff from hx ▸ POne.generic_mem)⟩

end
end Models

/-! ## Special fiber geometry -/

namespace ModelSpec.Base

open IsLocalRing

variable [IsDomain R] [IsDiscreteValuationRing R] {k : Type} [Field k] [IsAlgClosed k]
  {r : R →+* k}

lemma normal (b : Base q r) (hm : Safe q m) (x : Fiber (X m) R) :
    IsDomain ((Fiber (X m) R).Os x) ∧ IsIntegrallyClosed ((Fiber (X m) R).Os x) :=
  ((laws m).special b hm).normal x

lemma smooth (b : Base q r) (hm : Safe q m) {x : (X m).pt k} {α} (hx : Models x α)
    (hs : m.depth q = 0 ∨ ∃ P : α.E.Pt, P ≠ 0 ∧ (q : ℕ) • P = 0) :
    (Fiber.xmap R (volume m)).SmoothAt (Fiber.point x r).support :=
  ((laws m).special b hm).smooth hx hs

lemma regular (b : Base q r) (hm : Safe q m) {x : (X m).pt k} {α} (hx : Models x α) :
    IsRegularLocalRing ((Fiber (X m) R).Os (Fiber.point x r).support) :=
  ((laws m).special b hm).regular hx

lemma etale (b : Base q r) (hm : Safe q m) (h : m ≤ n)
    (eq : m.depth q = n.depth q) (g) {x : (X n).pt k} {α} (hx : Models x α) :
    (Fiber.xmap R (deck h g)).EtaleAt (Fiber.point x r).support :=
  witness.property.1.deck_etale b h g hm eq hx

end ModelSpec.Base

lemma dim_closed [IsDomain R] [IsDiscreteValuationRing R]
    (x : Fiber (X m) R) (hx : IsClosed {x}) :
    Order.coheight x = 2 :=
  coheight_finite_closed (lineBase R (jm m)) (IsDiscreteValuationRing.not_isField R) x hx

end OAI.NumberTheory.Transcendence.Modularity.LLC

/-! ## Isomorphisms of markings -/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Mark

variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S] {α β γ : Mark n R}

namespace Iso

variable (e : α.Iso β)

lemma hom_pt_mark (v) : e.iso.hom.pt (α.mark v) = β.mark v := e.pt_mark v

def refl (α : Mark n R) : α.Iso α :=
  ⟨.refl _, fun _ => EC.Iso.refl_pt _⟩

def trans (e' : β.Iso γ) : α.Iso γ :=
  ⟨e.iso.trans e'.iso, fun _ => by rw [EC.Iso.trans_pt, e.pt_mark, e'.pt_mark]⟩

def symm : β.Iso α :=
  ⟨e.iso.symm, fun _ => by rw [← e.pt_mark, EC.Iso.symm_apply_apply]⟩

@[simp] lemma refl_iso : (refl α).iso = .refl _ := rfl
@[simp] lemma trans_iso (e' : β.Iso γ) : (e.trans e').iso = e.iso.trans e'.iso := rfl
@[simp] lemma symm_iso : e.symm.iso = e.iso.symm := rfl

def map (f : R →+* S) : (α.map f).Iso (β.map f) :=
  ⟨e.iso.map f, fun _ => by rw [map_mark, ← EC.Iso.map_pt, e.pt_mark, map_mark]⟩

@[simp] lemma map_iso (f : R →+* S) : (e.map f).iso = e.iso.map f := rfl

lemma map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (fun e : α.Iso β => e.map f) :=
  fun _ _ h => Iso.ext (EC.Iso.map_injective hf (congrArg iso h))

def pre (p : Vec m →+ Vec n) : (α.pre p).Iso (β.pre p) :=
  ⟨e.iso, fun _ => e.pt_mark _⟩

def restrict (h : m ∣ n) : (α.restrict h).Iso (β.restrict h) := e.pre _

def change (g : GL (Fin 2) (ZMod n)) : (α.change g).Iso (β.change g) := e.pre _

@[simp] lemma pre_iso (p : Vec m →+ Vec n) : (e.pre p).iso = e.iso := rfl
@[simp] lemma restrict_iso (h : m ∣ n) : (e.restrict h).iso = e.iso := rfl
@[simp] lemma change_iso (g : GL (Fin 2) (ZMod n)) : (e.change g).iso = e.iso := rfl

include e
lemma full (h : α.Full) : β.Full := by
  intro v hv
  rw [← e.pt_mark]
  exact e.iso.isAff (h v hv)

lemma onto (h : α.Onto) : β.Onto := by
  intro P hP
  obtain ⟨Q,rfl⟩ := e.iso.pt.surjective P
  rw [← map_nsmul, map_eq_zero_iff _ e.iso.pt.injective] at hP
  obtain ⟨v,rfl⟩ := h Q hP
  exact ⟨v, (e.pt_mark v).symm⟩

end Iso

variable (α) {F : EC R}

/-- Transport along a curve isomorphism. -/
@[implicit_reducible]
def transport (e : α.E.Iso F) : Mark n R :=
  α.post e.hom.pt

lemma transport_E (e : α.E.Iso F) : (α.transport e).E = F := rfl

@[simp] lemma transport_mark (e : α.E.Iso F) (v) :
    (α.transport e).mark v = e.pt (α.mark v) := rfl

def isoTransport (e : α.E.Iso F) : α.Iso (α.transport e) :=
  ⟨e, fun _ => rfl⟩

@[simp] lemma isoTransport_iso (e : α.E.Iso F) : (α.isoTransport e).iso = e := rfl

lemma map_transport (e : α.E.Iso F) (f : R →+* S) :
    (α.transport e).map f = (α.map f).transport (e.map f) :=
  ext rfl (fun _ => congrArg EC.Pt.val (e.map_pt f _))

variable {α}

lemma Iso.transport (e : α.Iso β) : α.transport e.iso = β :=
  Mark.ext rfl (fun _ => congrArg EC.Pt.val (e.pt_mark _))

lemma Onto.exists_iso_change [NeZero n] (ha : α.Onto) (hb : β.Onto)
    (e : α.E.Iso β.E) :
    ∃ g, Nonempty ((α.change g).Iso β) := by
  obtain ⟨g,hg⟩ := ((α.isoTransport e).onto ha).exists_change hb rfl
  exact ⟨g, hg ▸ Nonempty.intro ((α.isoTransport e).change g)⟩

def negIso (α : Mark n R) : α.Iso (α.change (-1)) :=
  ⟨α.E.negIso, by intro v; simp [Matrix.neg_mulVec]⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Mark

namespace OAI.NumberTheory.Transcendence.Modularity.LLC
variable {m : Lvl} {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}

lemma ext_models [IsSeparated (toZ Z)] {f g : X m ⟶ Z}
    {a : K} (ha : Transcendental ℤ a)
    (h : ∀ {x : (X m).pt K} {α}, Models x α → α.E.j = a → f.pt x = g.pt x) :
    f = g := by
  apply hom_ext_gen (jm m) ha
  intro x hx
  have he : IsMax x.support := by
    rw [← Order.coheight_eq_zero, ← coheight_map (jm m), POne.coheight_zero,
      ← Scheme.pt.support_pt, hx, POne.fin_generic]
    exact ha
  obtain ⟨_,α,hα⟩ := Models.of_generic he
  rw [hα.jm_pt, POne.fin_inj] at hx
  exact h hα hx

lemma Models.transport {R : Type} [CommRing R] {x : (X m).pt R} {α} (h : Models x α)
    {F} (e : α.E.Iso F) :
    Models x (α.transport e) :=
  h.iso (α.isoTransport e)

end OAI.NumberTheory.Transcendence.Modularity.LLC
