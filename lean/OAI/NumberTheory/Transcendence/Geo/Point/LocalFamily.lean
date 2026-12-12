module

public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# Local points suffice to assemble a scheme over another

Over locally Noetherian `S`, present a family over `X : SFT S` on local
points. (Use all maps between local rings!) To check representability
by another `SFT`, it suffices to work locally on `X`.

See `SFT.LocalFamily.representable`. All gluing is forced. This combines
`LocalYoneda` with mathlib's relative gluing over a locally directed cover,
using as index set the basis of opens on which the family is represented.
-/

noncomputable section
open CategoryTheory Limits

universe u

open AlgebraicGeometry

@[expose] public section
namespace CategoryTheory.IsPullback

-- local analogue of `of_sftPt` in MixedTate.AV.Sections
lemma of_sftLocalPt {S : Scheme.{u}} {P X Y Z : SFT S} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g)
    (inj : ∀ {R : Type u} [CommRing R] [IsLocalRing R] {s : S.pt R} {z z' : P.pt s},
      a.pt z = a.pt z' → b.pt z = b.pt z' → z = z')
    (surj : ∀ {R : Type u} [CommRing R] [IsLocalRing R] {s : S.pt R} (x : X.pt s) (y : Y.pt s),
      f.pt x = g.pt y → ∃ z, a.pt z = x ∧ b.pt z = y) :
    IsPullback a b f g := by
  refine SFT.isPullback_of_hom (of_localPt (congrArg SFT.Hom.hom w) ?_ ?_)
  · intro R _ _ z z' e e'
    exact congrArg Subtype.val (inj (z := ⟨z, rfl⟩) (z' := ⟨z', by
      rw [← a.pt_over, ← a.pt_over z, e]⟩) (Subtype.ext e) (Subtype.ext e'))
  · intro R _ _ x y e
    obtain ⟨z, h, h'⟩ := surj ⟨x, rfl⟩ ⟨y, by rw [← g.pt_over, ← f.pt_over x, e]⟩ (Subtype.ext e)
    exact ⟨z.val, congrArg Subtype.val h, congrArg Subtype.val h'⟩

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{u}}

section

variable {X Y : SFT S} {R : Type u} [CommRing R] {s : S.pt R}

lemma Hom.injective_pt (f : X ⟶ Y) [Mono f.hom] :
    Function.Injective (f.pt : X.pt s → _) :=
  fun _ _ h => Subtype.ext (f.hom.pt_injective (congrArg Subtype.val h))

lemma Hom.mem_range_pt [IsLocalRing R] (f : X ⟶ Y) [IsOpenImmersion f.hom]
    (y : Y.pt s) : y ∈ Set.range f.pt ↔ y.val.support ∈ Set.range f.hom := by
  rw [← Scheme.pt.mem_range_pt_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, by rw [← f.pt_over, hx, y.property]⟩, Subtype.ext hx⟩

lemma mem_range_openImm [IsLocallyNoetherian S] [IsLocalRing R]
    (U : X.X.Opens) (x : X.pt s) :
    x ∈ Set.range (X.openImm U).pt ↔ x.val.support ∈ U := by
  rw [Hom.mem_range_pt, openImm_hom, U.range_ι]
  rfl

end

/-- Family over `X` described on local points. No need to separately check
composition/identity laws; they are forced if we have enough charts. -/
structure LocalFamily (X : SFT S) where
  pt {R : Type u} [CommRing R] [IsLocalRing R] (s : S.pt R) : Type u
  map {R T : Type u} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    {s : S.pt R} (φ : R →+* T) : pt s → pt (s.map φ)
  proj {R : Type u} [CommRing R] [IsLocalRing R] {s : S.pt R} : pt s → X.pt s
  proj_map {R T : Type u} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    {s : S.pt R} (φ : R →+* T) (x : pt s) :
    proj (map φ x) = (proj x).map φ

namespace LocalFamily

variable {X : SFT S} (F : LocalFamily X)

structure Chart (U : X.X.Opens) where
  Y : SFT S
  coord {R : Type u} [CommRing R] [IsLocalRing R] {s : S.pt R} : Y.pt s → F.pt s
  coord_map {R T : Type u} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    {s : S.pt R} (y : Y.pt s) (φ : R →+* T) :
    coord (y.map φ) = F.map φ (coord y)
  inj {R : Type u} [CommRing R] [IsLocalRing R] {s : S.pt R} :
    Function.Injective (coord : Y.pt s → _)
  range {R : Type u} [CommRing R] [IsLocalRing R] {s : S.pt R} (x : F.pt s) :
    x ∈ Set.range coord ↔ (F.proj x).val.support ∈ U

namespace Chart

variable {F} {U V W : X.X.Opens} (C : F.Chart U) (D : F.Chart V)
    {R : Type u} [CommRing R] [IsLocalRing R] {s : S.pt R}

lemma support (y : C.Y.pt s) : (F.proj (C.coord y)).val.support ∈ U :=
  (C.range _).mp ⟨y, rfl⟩

variable [IsLocallyNoetherian S]

lemma exists_π :
    ∃ p : C.Y ⟶ X.openSub U, ∀ {R : Type u} [CommRing R] [IsLocalRing R]
      {s : S.pt R} (y : C.Y.pt s), (X.openImm U).pt (p.pt y) = F.proj (C.coord y) := by
  obtain ⟨f, hf⟩ := exists_hom_of_localPt (fun y => F.proj (C.coord y)) (by
    intros; rw [C.coord_map, F.proj_map])
  obtain ⟨p, hp⟩ := (X.openImm U).lifts_of_localPt f (by
    intros; rw [hf, mem_range_openImm]; apply support)
  exact ⟨p, fun y => by rw [← pt_comp, hp, hf]⟩

def π : C.Y ⟶ X.openSub U := C.exists_π.choose

@[simp] lemma π_spec (y : C.Y.pt s) :
    (X.openImm U).pt (C.π.pt y) = F.proj (C.coord y) :=
  C.exists_π.choose_spec y

include C in
/-- A chart over every smaller open. -/
lemma down (h : V ≤ U) : Nonempty (F.Chart V) := by
  let p := C.π ≫ X.openImm U
  let W := p.hom ⁻¹ᵁ V
  let j := C.Y.openImm W
  refine ⟨⟨C.Y.openSub W, fun y => C.coord (j.pt y),
    fun _ _ => by rw [Hom.pt_map, C.coord_map],
    fun e => j.injective_pt (C.inj e), ?_⟩⟩
  intro R _ _ s x
  have test (y : C.Y.pt s) :
      y ∈ Set.range j.pt ↔ (F.proj (C.coord y)).val.support ∈ V := by
    rw [← C.π_spec, ← pt_comp]
    exact mem_range_openImm W y
  constructor
  · rintro ⟨z, rfl⟩
    exact (test _).mp ⟨z, rfl⟩
  · intro e
    obtain ⟨y, rfl⟩ := (C.range _).mpr (h e)
    obtain ⟨z, rfl⟩ := (test y).mpr e
    exact ⟨z, rfl⟩

lemma exists_trans (h : U ≤ V) :
    ∃ f : C.Y ⟶ D.Y, ∀ {R : Type u} [CommRing R] [IsLocalRing R]
      {s : S.pt R} (y : C.Y.pt s), D.coord (f.pt y) = C.coord y := by
  choose z hz using (fun {R : Type u} [CommRing R] [IsLocalRing R]
    {s : S.pt R} (y : C.Y.pt s) => (D.range _).mpr (h (C.support y)))
  obtain ⟨f, hf⟩ := exists_hom_of_localPt (fun y => z y) (by
    intros; apply D.inj; rw [hz, C.coord_map, D.coord_map, hz])
  exact ⟨f, fun _ => by rw [hf, hz]⟩

def trans (h : U ≤ V) : C.Y ⟶ D.Y :=
  (C.exists_trans D h).choose

@[simp] lemma coord_trans (h : U ≤ V) (y : C.Y.pt s) :
    D.coord ((C.trans D h).pt y) = C.coord y :=
  (C.exists_trans D h).choose_spec y

lemma pb (h : U ≤ V) : IsPullback (C.trans D h) C.π D.π (X.openIncl h) := by
  refine .of_sftLocalPt ?_ ?_ ?_
  · rw [← cancel_mono (X.openImm V), Category.assoc C.π, openIncl_imm]
    apply Hom.ext_local_pt
    intros; simp
  · intro R _ _ s x y e _
    exact C.inj (by rw [← C.coord_trans D h x, e, coord_trans])
  · intro R _ _ s x y e
    have w : F.proj (D.coord x) = (X.openImm U).pt y := by
      rw [← D.π_spec, e, ← pt_comp, openIncl_imm]
    obtain ⟨z, hz⟩ := (C.range (D.coord x)).mpr (by
      rw [← mem_range_openImm, w]; exact ⟨_, rfl⟩)
    exact ⟨z, D.inj (by simp [hz]),
      (X.openImm U).injective_pt (by rw [C.π_spec, hz, w])⟩

end Chart

def Covered : Prop :=
  ∀ x : X.X, ∃ U, x ∈ U ∧ Nonempty (F.Chart U)

/-- Global model. -/
structure Model where
  Y : SFT S
  coord {R : Type u} [CommRing R] [IsLocalRing R] {s : S.pt R} : Y.pt s ≃ F.pt s
  coord_map {R T : Type u} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    {s : S.pt R} (y : Y.pt s) (φ : R →+* T) :
    coord (y.map φ) = F.map φ (coord y)

end LocalFamily
end AlgebraicGeometry.SFT
end

namespace AlgebraicGeometry.SFT.LocalFamily

variable {S : Scheme.{u}} {X : SFT S} (F : LocalFamily X)

namespace Gluing

abbrev Index := { U : X.X.Opens // Nonempty (F.Chart U) }

variable {F}

def C (i : Index F) : F.Chart i.val := i.prop.some

open TopologicalSpace

/-- Use all chart opens as a directed open cover. -/
def cov (h : F.Covered) : X.X.OpenCover :=
  X.X.openCoverOfIsOpenCover (fun i : Index F => i.val)
    (top_unique fun x _ => Opens.mem_iSup.mpr <| by
      obtain ⟨U, hx, hU⟩ := h x; exact ⟨⟨U, hU⟩, hx⟩)

variable (h : F.Covered)

instance : Preorder (cov h).I₀ := inferInstanceAs (Preorder (Index F))

set_option backward.isDefEq.respectTransparency false in
lemma opensRange (i : Index F) : ((cov h).f i).opensRange = i.val := by
  change i.val.ι.opensRange = _
  simp

variable [IsLocallyNoetherian S]

set_option backward.isDefEq.respectTransparency false in
instance : (cov h).LocallyDirected :=
  .ofIsBasisOpensRange
    (by
      rintro (i : Index F) (j : Index F)
      rw [opensRange, opensRange]; rfl)
    (Opens.isBasis_iff_nbhd.mpr fun {U x} hx => by
      obtain ⟨V, hV, ⟨D⟩⟩ := h x
      exact ⟨U ⊓ V, ⟨_, opensRange h ⟨_, D.down inf_le_right⟩⟩, ⟨hx, hV⟩, inf_le_left⟩)

abbrev idx (i : (cov h).I₀) : Index F := i

abbrev chart (i : (cov h).I₀) : F.Chart (idx h i).val := C (idx h i)

def diagram : (cov h).I₀ ⥤ SFT S where
  obj i := (chart h i).Y
  map {i j} f := (chart h i).trans (chart h j) (leOfHom f)
  map_id i := Hom.ext_local_pt _ _ (by intros; apply (chart h i).inj; simp)
  map_comp {i j k} _ _ := Hom.ext_local_pt _ _ (by intros; apply (chart h k).inj; simp)

set_option backward.isDefEq.respectTransparency false in
lemma diagram_pb {i j : (cov h).I₀} (f : i ⟶ j) :
    IsPullback ((diagram h).map f).hom (chart h i).π.hom
      (chart h j).π.hom ((cov h).trans f) := by
  have e : (cov h).trans f = (X.openIncl
      (show (idx h i).val ≤ (idx h j).val from leOfHom f)).hom := by
    erw [← cancel_mono ((cov h).f j), Scheme.Cover.trans_map]
  rw [e]
  exact isPullback_hom ((chart h i).pb _ _)

def data : (cov h).RelativeGluingData where
  functor := diagram h ⋙ forget S
  natTrans := {
    app := fun i => (chart h i).π.hom
    naturality := fun _ _ f => (diagram_pb h f).w
  }
  equifibered := fun _ _ f => diagram_pb h f

set_option backward.isDefEq.respectTransparency false in
instance : IsSFT (data h).toBase := by
  apply IsZariskiLocalAtTarget.of_openCover (cov h)
  intro i
  have pb := ((data h).isPullback_natTrans_ι_toBase i).flip
  change IsSFT (pullback.snd ..)
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsSFT) pb.isoPullback.hom _).mp ?_
  refine Eq.mpr (congrArg IsSFT pb.isoPullback_hom_snd) ?_
  exact inferInstanceAs (IsSFT (chart h i).π.hom)

variable (F) in
structure Cone where
  Y : SFT S
  p : Y ⟶ X
  j (i : Index F) : (C i).Y ⟶ Y
  pb (i : Index F) : IsPullback (j i).hom (C i).π.hom p.hom (X.openImm i.val).hom
  trans {i k : Index F} (e : i ≤ k) : (C i).trans (C k) e ≫ j k = j i

include h in
lemma cone : Nonempty (Cone F) := by
  let Y : SFT S := ⟨_, (data h).toBase ≫ X.π⟩
  let j (i : Index F) : (C i).Y ⟶ Y := ⟨colimit.ι (data h).functor i, by
    exact (Category.assoc _ (data h).toBase X.π).symm.trans
      ((congrArg (· ≫ X.π) ((data h).ι_toBase i)).trans ((C i).π ≫ X.openImm i.val).over)⟩
  exact ⟨⟨Y, ⟨_, rfl⟩, j, fun i => ((data h).isPullback_natTrans_ι_toBase i).flip,
    fun e => Hom.ext (colimit.w (data h).functor (homOfLE e))⟩⟩

namespace Cone

variable (q : Cone F) {R : Type u} [CommRing R] [IsLocalRing R] {s : S.pt R}

instance (i : Index F) : IsOpenImmersion (q.j i).hom :=
  MorphismProperty.of_isPullback (q.pb i).flip inferInstance

lemma proj (i : Index F) (z : (C i).Y.pt s) :
    q.p.pt ((q.j i).pt z) = F.proj ((C i).coord z) := by
  rw [← Chart.π_spec]
  exact Subtype.ext ((q.pb i).pt_comm _)

lemma range (i : Index F) (y : q.Y.pt s) :
    y ∈ Set.range (q.j i).pt ↔ (q.p.pt y).val.support ∈ i.val := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [proj]
    exact (C i).support z
  · rw [← mem_range_openImm]
    rintro ⟨x, hx⟩
    exact ⟨⟨(q.pb i).ptLift y.val x.val (congrArg Subtype.val hx.symm),
      by erw [← (q.j i).pt_over, IsPullback.ptLift_fst, y.property]⟩,
      Subtype.ext ((q.pb i).ptLift_fst y.val x.val (congrArg Subtype.val hx.symm))⟩

include h in
lemma cover (y : q.Y.pt s) : ∃ i, ∃ z, (q.j i).pt z = y := by
  obtain ⟨U, hx, hU⟩ := h (q.p.pt y).val.support
  exact ⟨⟨U, hU⟩, (q.range _ y).mpr hx⟩

lemma agree {i k : Index F} (z : (C i).Y.pt s) (w : (C k).Y.pt s)
    (e : (q.j i).pt z = (q.j k).pt w) :
    (C i).coord z = (C k).coord w := by
  let m : Index F := ⟨i.val ⊓ k.val, (C i).down inf_le_left⟩
  let y := (q.j k).pt w
  obtain ⟨v, hv⟩ := (q.range m y).mpr
    ⟨(q.range i y).mp ⟨z, e⟩, (q.range k y).mp ⟨w, rfl⟩⟩
  have key (a : Index F) (h : m ≤ a) (x : (C a).Y.pt s) (hx : (q.j a).pt x = y) :
      (C a).coord x = (C m).coord v := by
    have eq : x = ((C m).trans (C a) h).pt v :=
      (q.j a).injective_pt (by rw [← pt_comp, q.trans h, hv, hx])
    rw [eq, Chart.coord_trans]
  exact (key i (show m.val ≤ i.val from inf_le_left) z e).trans
    (key k (show m.val ≤ k.val from inf_le_right) w rfl).symm

include h in
lemma exists_coord (y : q.Y.pt s) :
    ∃ a : F.pt s, ∀ i z, (q.j i).pt z = y → a = (C i).coord z := by
  obtain ⟨_, w, rfl⟩ := q.cover h y
  exact ⟨_, fun _ z eq => q.agree w z eq.symm⟩

def coord (h : F.Covered) (y : q.Y.pt s) : F.pt s := (q.exists_coord h y).choose

lemma coord_spec (i : Index F) (z : (C i).Y.pt s) :
    q.coord h ((q.j i).pt z) = (C i).coord z :=
  (q.exists_coord h _).choose_spec _ _ rfl

lemma proj_coord (y : q.Y.pt s) : F.proj (q.coord h y) = q.p.pt y := by
  obtain ⟨i, z, rfl⟩ := q.cover h y
  rw [q.coord_spec, q.proj]

lemma inj {y y' : q.Y.pt s} (e : q.coord h y = q.coord h y') : y = y' := by
  obtain ⟨i, z, rfl⟩ := q.cover h y
  rw [q.coord_spec] at e
  obtain ⟨w, rfl⟩ := (q.range i y').mpr (by rw [← q.proj_coord h, ← e]; apply Chart.support)
  rw [q.coord_spec] at e
  rw [(C i).inj e]

lemma surj (a : F.pt s) : a ∈ Set.range (q.coord h) := by
  obtain ⟨U, hx, hU⟩ := h (F.proj a).val.support
  obtain ⟨z, rfl⟩ := ((C (F := F) ⟨U, hU⟩).range a).mpr hx
  exact ⟨_, q.coord_spec h _ z⟩

end Cone
end Gluing

/-- A family over `X`, presented on local points and locally representable
on an open cover of `X`, is representable. -/
public theorem representable [IsLocallyNoetherian S] (h : F.Covered) :
    Nonempty F.Model := by
  obtain ⟨q⟩ := Gluing.cone h
  refine ⟨⟨q.Y, Equiv.ofBijective (q.coord h) ⟨fun _ _ => q.inj h, q.surj h⟩, ?_⟩⟩
  intro R T _ _ _ _ s y φ
  change q.coord h (y.map φ) = F.map φ (q.coord h y)
  obtain ⟨i, z, rfl⟩ := q.cover h y
  rw [← Hom.pt_map, q.coord_spec, q.coord_spec, Chart.coord_map]

end AlgebraicGeometry.SFT.LocalFamily
