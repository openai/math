module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionRelative
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Cofiltered

/-!
# Dévissage and localization

Here we work with categories having all images, and apply the relative
criterion for mono moves. The criterion asks about paths on flags:

* For dévissage, the socle on an ambient object carries the induced
  flag. Factoring through such a flag gives a contraction.
* For localization, lift flags by lifting filtrations into torsion-free
  objects. Refining a lift means finding an admissible subflag still
  inducing a lift. Refine into objects which have not only torsion-free
  ambient object but also torsion-free tail quotients. Using these,
  show cofilteredness of the category of lifts (and apply theorem A).

We also assemble the results to date on the `model`, leaving just the
split theorem to be supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits
namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Flags
open Slot

variable {a : SimplexCategory} {C : PCat}

lemma epi_iff_head [HasAllImages C] {X Y : Flags a C} (p : X ⟶ Y) :
    AdEpi p ↔ ∀ i, AdEpi (p.hom.app (head i)) := by
  rw [epi_iff]
  refine ⟨fun h _ => h _, fun h s => Pepi.adEpi (Pepi.right (f := X.obj.map (fromHead s)) ?_)⟩
  rw [p.hom.naturality]
  exact (h _).surj.comp (Y.ses_head s).surj

lemma mono_iff_tail [HasAllImages C] {X Y : Flags a C} (p : X ⟶ Y) :
    AdMono p ↔ ∀ i, AdMono (p.hom.app (tail i)) := by
  rw [mono_iff]
  refine ⟨fun h _ => h _, fun h s => Pmono.adMono (Pmono.left (g := Y.obj.map (toTail s)) ?_)⟩
  rw [← p.hom.naturality]
  exact (X.ses_tail s).inj.comp (h _).inj

def inclusions (X : Flags a C) : X.filt ⟶ (Functor.const _).obj X.ambient where
  app := X.embed
  naturality _ _ f := (X.headMap_embed f.le).trans (Category.comp_id _).symm

variable [HasAllImages C]

lemma image_ambient (X : Flags a C) {B : C} (f : X.ambient ⟶ B) :
    ∃ (Y : Flags a C) (p : X ⟶ Y) (g : Y.ambient ⟶ B),
      AdEpi p ∧ AdMono g ∧ ambMap p ≫ g = f := by
  obtain ⟨F,q,m,e,d,r⟩ := HasAllImages.factor (inclusions X ≫ (Functor.const _).map f)
  obtain ⟨Y,⟨i⟩⟩ := of_filt F ((e.app 0).surj.isZero (filt_zero X)) fun j k u => by
    refine Pmono.adMono (Pmono.left (g := m.app k) ?_)
    erw [m.naturality, Functor.const_obj_map, Category.comp_id]
    exact (d.app j).inj
  obtain ⟨p,l⟩ := filtFun.map_surjective (X := X) (Y := Y) (q ≫ i.hom)
  have lp (j) : p.hom.app (head j) = q.app j ≫ i.hom.app j := NatTrans.congr_app l j
  let j := Fin.last a.len
  refine ⟨Y,p,i.inv.app j ≫ m.app j,(epi_iff_head p).mpr ?_,
    ((Pmono.of_iso (i.app j).inv).comp (d.app j).inj).adMono,?_⟩
  · intro k; rw [lp]; exact ((e.app k).surj.comp (.of_iso (i.app k).hom)).adEpi
  · change p.hom.app (head j) ≫ _ = _
    erw [lp, Category.assoc, i.hom_inv_id_app_assoc]
    exact (NatTrans.congr_app r j).trans
      ((congrArg (· ≫ f) X.embed_last).trans (Category.id_comp _))

/-- Endow a subobject with induced flag. -/
lemma sub_ambient (X : Flags a C) {B : C} {i : B ⟶ X.ambient} (hi : AdMono i) :
    ∃ (Y : Flags a C) (j : Y ⟶ X) (e : Y.ambient ≅ B),
      AdMono j ∧ ambMap j = e.hom ≫ i := by
  obtain ⟨_,q,s⟩ := hi
  obtain ⟨_,_,m,⟨Y,j,t⟩,hm,rfl⟩ := image_ambient X q
  have := isIso_of_probe hm.inj s.surj.right
  obtain ⟨e,l⟩ := (t.base.app (total a)).alignLeft s (b := 𝟙 _) (c := m) (Category.id_comp _).symm
  exact ⟨Y,j,e,t.adMono,(Category.comp_id _).symm.trans l⟩

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Flags

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction

/-! ## Dévissage

On the ambient object take a socle with induced flag.
-/

namespace Dev

open Flags Slot

variable {C : PCat} [IsExact C] [HasAllImages C]
variable {P : ObjectProperty C} (p : Devissage P)
variable {a : SimplexCategory} {X Y Z : Flags a C}

include p

omit [IsExact C] [HasAllImages C] in
lemma slots_of (x : P X.ambient) : slots P a X :=
  fun s => p.quot (X.ses_head s).surj (p.sub (X.ses_ambient _).inj x)

omit p [IsExact C] [HasAllImages C] in
structure Part (P : ObjectProperty C) (X : Flags a C) where
  obj : Flags a C
  rest : Flags a C
  i : obj ⟶ X
  q : X ⟶ rest
  ses : SES i q
  first : P obj.ambient
  second : P rest.ambient
  kill {B : C} (f : B ⟶ X.ambient) : P B → f ≫ ambMap q = 0

omit [IsExact C] in
lemma exists_part (X : Flags a C) : Nonempty (Part P X) := by
  obtain ⟨_,_,i,f,s,l,r,k⟩ := p.socle X.ambient
  obtain ⟨Z,q,g,⟨Y,j,t⟩,m,rfl⟩ := image_ambient X f
  obtain ⟨u,e⟩ := s.lift (ambMap j) (by
    rw [← Category.assoc, show ambMap j ≫ ambMap q = 0 from
      (t.base.app _).comp_zero, zero_comp])
  exact ⟨⟨Y,Z,j,q,t,p.sub (Pmono.left (g := i)
    (by rw [e]; exact (t.base.app _).inj)) l,p.sub m.inj r,fun f h =>
      m.inj.cancel.mp (by rw [Category.assoc,k _ h,zero_comp])⟩⟩

omit p [IsExact C] [HasAllImages C] in
lemma restrict (x : Part P X) (y : Part P Y) (f : X ⟶ Y) :
    ∃ g, g ≫ y.i = x.i ≫ f :=
  y.ses.lift _ (ambient_ext (y.kill (ambMap (x.i ≫ f)) x.first))

lemma cross (x : Part P X) (y : Part P Y) (f : X ⟶ Y)
    (h : Up (slots P a) f) :
    Up (slots P a) (x.i ≫ f) := by
  obtain ⟨R,r,s,c⟩ := h
  obtain ⟨Z,q,t⟩ := x.ses.adMono.comp s.adMono
  refine ⟨Z,q,t,slots_of p ?_⟩
  -- Intersection of X with y.obj is x.obj; hence Z embeds into R ⊕ y.rest
  let b := BiprodData.std R.ambient y.rest.ambient
  obtain ⟨I,e,m,⟨K,j,u⟩,im,w⟩ :=
    HasAllImages.factor (b.lift (ambMap r) (ambMap y.q))
  have k : j ≫ b.lift (ambMap r) (ambMap y.q) = 0 := by
    rw [← w, ← Category.assoc, u.comp_zero, zero_comp]
  obtain ⟨d,hd⟩ := (y.ses.base.app (total a)).lift j (by
    simpa using congrArg (· ≫ b.snd) k)
  have ak := p.sub (Pmono.left (f := d) (g := ambMap y.i) (by
    rw [show d ≫ ambMap y.i = j from hd]; exact u.inj)) y.first
  obtain ⟨l,hl⟩ := (s.base.app (total a)).lift j (by
    simpa using congrArg (· ≫ b.fst) k)
  obtain ⟨n,hn⟩ := (x.ses.base.app (total a)).lift l (x.kill _ ak)
  obtain ⟨z,hz⟩ := u.descend (ambMap q) (by
    rw [← hl, ← hn, Category.assoc, Category.assoc, ← Category.assoc _ (f.hom.app _)]
    exact (congrArg (n ≫ ·) (t.base.app (total a)).comp_zero).trans comp_zero)

  exact p.quot (Pepi.right (g := z) (f := e) (by rw [hz]; exact (t.base.app _).surj))
    (p.sub im.inj (p.sum b (c _) y.second))

omit [IsExact C] in
lemma final {f : X ⟶ Y} (y : P Y.ambient)
    (h : ∀ s, Pmono (f.hom.app s)) : Up (slots P a) f := by
  obtain ⟨_,_,t⟩ := (mono_iff f).mpr fun s => (h s).adMono
  exact ⟨_,_,t, slots_of p (p.quot (t.base.app _).surj y)⟩

open Moves
open scoped ZeroObject

lemma empty : (rising (.of_sq p.toClosedSQ)).ContractibleFlags := by
  intro a
  let S (X : Flags a C) := Classical.choice (exists_part p X)
  choose g hg using fun {X Y} (f : X ⟶ Y) => restrict (S X) (S Y) f
  let F : Flags a C ⥤ Flags a C := {
    obj X := (S X).obj
    map := g
    map_id X := (S X).ses.inj.cancel.mp (by simp [hg])
    map_comp _ _ := (S _).ses.inj.cancel.mp (by
      rw [hg, Category.assoc, hg, ← Category.assoc (g _), hg, Category.assoc]) }
  let u : F ⟶ 𝟭 _ := ⟨fun X => (S X).i, fun _ _ f => hg f⟩

  have pair := ClosedPair.of_sq p.toClosedSQ
  let M := (rising pair).flags a
  have c : ∀ {X Y} (f : X ⟶ Y), M.ok f → M.ok (F.map f ≫ u.app Y) := by
    intro X Y f h
    rw [u.naturality]
    exact (flags_rise_iff pair _).mpr
      (cross p (S X) (S Y) f ((flags_rise_iff pair _).mp h))
  have m : M.Maps M F :=
    fun _ Y f h => (flags_rise_iff pair _).mpr
      (final p (S Y).first (fun s =>
        Pmono.left (g := (u.app Y).hom.app s) (Up.mono (c f h s)).inj))
  refine contracts 0 (fun i => (slide (M.maps_const M 0) m 0 ?_ i).trans
    (slide m M.maps_id u (fun _ _ f => c f) i))
  intro _ Y _ _
  exact (flags_rise_iff pair _).mpr (final p (S Y).first fun s =>
    Pmono.of_isZero ((Flags.zero_iff _).mp (isZero_zero _) s) _)

end Dev

open PCat

/-- Dévissage. -/
theorem devissage {C : PCat} [IsExact C] [HasAllImages C]
    {P : ObjectProperty C} (p : Devissage P) : (k.map (incl P)).Qiso :=
  Relative.rising_qiso _ (Dev.empty p)

/-! ## Localization on flags -/

namespace Loc
open Slot Flags Moves

variable {C D : PCat} [HasAllImages C] {f : C ⟶ D} {a : SimplexCategory}
variable {A B : C}

omit [HasAllImages C] in
lemma tf_sub {m : A ⟶ B} (t : TF f.F B) (h : Pmono m) :
    TF f.F A :=
  fun _ n => ⟨fun _ _ => h.cancel.mp ((t _ n).allEq ..)⟩

lemma tf_eq (t : TF f.F B) {u v : A ⟶ B} (e : f.F.map u = f.F.map v) : u = v :=
  sub_eq_zero.mp (TF.detect t f.exact _ (by rw [f.F.map_sub,e,sub_self]))

omit [HasAllImages C] in
lemma tf_zero (t : TF f.F A) (n : IsZero (f.F.obj A)) : IsZero A :=
  (IsZero.iff_id_eq_zero _).mpr ((t _ n).allEq ..)

lemma tf_mono (t : TF f.F A) {m : A ⟶ B} (h : Pmono (f.F.map m)) : AdMono m := by
  obtain ⟨_,e,j,⟨_,i,s⟩,⟨_,_,r⟩,rfl⟩ := HasAllImages.factor m
  rw [f.F.map_comp] at h
  have := s.isIso_snd (tf_zero (tf_sub t s.inj) ((f.exact.map s).isZero_left h.left))
  exact (r.pre e).adMono

/-! ### Existence of lifts by lifting filtrations -/

structure Lift (f : C ⟶ D) (x : D) where
  obj : C
  tf : TF f.F obj
  iso : f.F.obj obj ≅ x

omit [HasAllImages C] in
lemma has_lift (h : IsLoc f.F) (x : D) : Nonempty (Lift f x) := by
  have := h.essSurj
  obtain ⟨A,m,_,_,t⟩ := h.free (f.F.objPreimage x)
  exact ⟨⟨A,t,asIso (f.F.map m) ≪≫ f.F.objObjPreimageIso x⟩⟩

def HasArrow {x y : D} (X : Lift f x) (Y : Lift f y) (g : x ⟶ y) : Prop :=
  ∃ u : X.obj ⟶ Y.obj, f.F.map u ≫ Y.iso.hom = X.iso.hom ≫ g

omit [HasAllImages C] in
lemma lift_source (h : IsLoc f.F) {I : Type} [Finite I] {x : D} {y : I → D}
    (Y : ∀ i, Lift f (y i)) (g : ∀ i, x ⟶ y i) :
    ∃ X : Lift f x, ∀ i, HasArrow X (Y i) (g i) := by
  classical
  suffices H : ∀ S : Finset I, ∃ X : Lift f x, ∀ i ∈ S, HasArrow X (Y i) (g i) by
    let := Fintype.ofFinite I
    simpa using H Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨(has_lift h x).some, by simp⟩

  | @insert i S _ ih =>
    obtain ⟨X,q⟩ := ih
    obtain ⟨B,m,u,d,_,e⟩ := h.lift (X.iso.hom ≫ g i ≫ (Y i).iso.inv)
    refine ⟨⟨B, tf_sub X.tf d.inj, asIso (f.F.map m) ≪≫ X.iso⟩, fun j hj => ?_⟩
    change ∃ _, f.F.map _ ≫ _ = (f.F.map m ≫ X.iso.hom) ≫ g j
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨u, by simp [e]⟩
    · obtain ⟨v,hv⟩ := q _ hj
      exact ⟨m ≫ v, by simp [hv]⟩

omit [HasAllImages C] in
lemma lift_family (h : IsLoc f.F) (x : V a ⥤ D) :
    ∃ X : ∀ i, Lift f (x.obj i), ∀ ⦃i j⦄ (g : i ⟶ j), HasArrow (X i) (X j) (x.map g) := by
  have w : WellFounded ((· > ·) : V a → V a → Prop) := wellFounded_gt
  choose next q using fun i (Y : ∀ j : {j // i < j}, Lift f (x.obj j.val)) =>
    lift_source h Y (fun j => x.map (homOfLE j.property.le))
  let X := w.fix fun i Z => next i fun j => Z j.val j.property
  refine ⟨X, fun i j g => ?_⟩
  rcases g.le.eq_or_lt with rfl|lt
  · rw [show g = 𝟙 _ from Subsingleton.elim ..]
    exact ⟨𝟙 _, by simp⟩
  · unfold X; rw [w.fix_eq]
    exact q i _ ⟨j,lt⟩

lemma lift_flag (h : IsLoc f.F) (Y : Flags a D) :
    ∃ X : Flags a C, Nonempty ((push a f).F.obj X ≅ Y) := by
  obtain ⟨W,q⟩ := lift_family h Y.filt
  choose map e using fun {i j} (g : i ⟶ j) => q g
  let F : V a ⥤ C := {
    obj i := (W i).obj
    map := map
    map_id i := tf_eq (W i).tf (by rw [← cancel_mono (W i).iso.hom, e, Y.filt.map_id, f.F.map_id, Category.id_comp, Category.comp_id])
    map_comp {i j k} g t := tf_eq (W k).tf (by
      rw [← cancel_mono (W k).iso.hom, e, f.F.map_comp, Category.assoc, e]
      rw [← Category.assoc (f.F.map _), e, Category.assoc, Y.filt.map_comp]) }
  have z := tf_zero (W 0).tf (Y.filt_zero.of_iso (W 0).iso)
  have m {i j} (g : i ⟶ j) : AdMono (F.map g) := by
    apply tf_mono (W i).tf
    refine Pmono.left (g := (W j).iso.hom) ?_
    change Pmono (f.F.map (map g) ≫ _)
    rw [e]
    exact (Pmono.of_iso _).comp (Y.filt_adMono g).inj
  obtain ⟨X,⟨s⟩⟩ := of_filt F z @m
  exact ⟨X, ⟨filtFun.preimageIso
    (Functor.isoWhiskerRight s.symm f.F ≪≫ NatIso.ofComponents (fun i => (W i).iso) e)⟩⟩

/-! ### Refining lifts -/

variable {X Y Z : Flags a C}

def Dense (f : C ⟶ D) (u : X ⟶ Y) : Prop :=
  AdMono u ∧ IsIso ((push a f).F.map u)

section
omit [HasAllImages C]

lemma Dense.id [IsExact C] (X : Flags a C) : Dense f (𝟙 X) :=
  ⟨.of_iso _, by rw [CategoryTheory.Functor.map_id]; infer_instance⟩

lemma Dense.comp [IsExact C] {u : X ⟶ Y} {v : Y ⟶ Z}
    (hu : Dense f u) (hv : Dense f v) : Dense f (u ≫ v) :=
  ⟨hu.1.comp hv.1, by have := hu.2; have := hv.2; rw [Functor.map_comp]; infer_instance⟩

lemma zero_ambient (x : IsZero X.ambient) : IsZero X :=
  (IsZero.iff_id_eq_zero _).mpr (ambient_ext (x.eq_of_src ..))

lemma dense_of_ambient {u : X ⟶ Y} (m : AdMono u) (h : IsIso (f.F.map (ambMap u))) :
    Dense f u := by
  refine ⟨m, ?_⟩
  obtain ⟨_,_,s⟩ := m
  exact ((push a f).exact.map s).isIso_fst (zero_ambient
    ((s.base.app (total a)).null_iff_mono f.exact |>.mpr h))

end

lemma kill (X : Flags a C) (u : X.ambient ⟶ A) (h : f.F.map u = 0) :
    ∃ (Z : Flags a C) (j : Z ⟶ X), Dense f j ∧ ambMap j ≫ u = 0 := by
  obtain ⟨Y,q,m,⟨Z,j,s⟩,hm,rfl⟩ := image_ambient X u
  have hz : IsZero (f.F.obj Y.ambient) := by
    rw [IsZero.iff_id_eq_zero, ← (hm.map f.exact).inj.cancel,
        ← (f.exact.map (s.base.app (total a))).surj.cancel]
    rw [Category.id_comp, zero_comp, comp_zero]
    exact (f.F.map_comp _ _).symm.trans h
  refine ⟨Z,j,⟨s.adMono, ((push a f).exact.map s).isIso_fst (zero_ambient hz)⟩,?_⟩
  rw [← Category.assoc, show ambMap j ≫ ambMap q = 0 from (s.base.app _).comp_zero, zero_comp]

lemma equalize {u v : X ⟶ Y} (e : (push a f).F.map u = (push a f).F.map v) :
    ∃ (Z : Flags a C) (j : Z ⟶ X), Dense f j ∧ j ≫ u = j ≫ v := by
  obtain ⟨Z,j,d,k⟩ := kill X (ambMap u - ambMap v) (f := f)
    (by rw [Functor.map_sub, sub_eq_zero]; exact congrArg ambMap e)
  rw [Preadditive.comp_sub, sub_eq_zero] at k
  exact ⟨Z,j,d,ambient_ext k⟩

lemma shrink_one (h : IsLoc f.F) (X : Flags a C) (i : V a) :
    ∃ (Z : Flags a C) (j : Z ⟶ X), Dense f j ∧ TF f.F (Z.obj.obj (tail i)) := by
  obtain ⟨_,m,⟨_,q,s⟩,iso,t⟩ := h.free (X.obj.obj (tail i))
  have hz := (s.null_iff_mono f.exact).mpr iso
  obtain ⟨Z,j,d,k⟩ := kill X (X.quo i ≫ q) (f := f)
    (Limits.IsZero.eq_of_tgt hz _ _)
  obtain ⟨b,e⟩ := s.lift (j.hom.app _) ((Z.ses_ambient i).surj.cancel.mp (by
    rw [quo_app_assoc, comp_zero]; exact k))
  exact ⟨Z,j,d, tf_sub t (Pmono.left (f := b) (g := m) (by
    rw [e]; exact ((mono_iff _).mp d.1 _).inj))⟩

def Free (f : C ⟶ D) (X : Flags a C) : Prop :=
  ∀ i, TF f.F (X.obj.obj (tail i))

lemma shrink [IsExact C] (h : IsLoc f.F) (X : Flags a C) :
    ∃ (Z : Flags a C) (j : Z ⟶ X), Dense f j ∧ Free f Z := by
  suffices ∀ S : Finset (V a), ∃ (Z : Flags a C) (j : Z ⟶ X), Dense f j ∧
      ∀ i ∈ S, TF f.F (Z.obj.obj (tail i)) by
    simpa [Free] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_,_, .id X, by simp⟩

  | @insert i S _ ih =>
    obtain ⟨Y,b,d,t⟩ := ih
    obtain ⟨Z,g,e,u⟩ := shrink_one h Y i
    refine ⟨_,_, e.comp d,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact u
    · exact tf_sub (t k hk) (((mono_iff g).mp e.1 (tail k)).inj)

lemma free_mono (x : Free f X) {u : X ⟶ Y} (h : IsIso ((push a f).F.map u)) :
    Dense f u :=
  ⟨(mono_iff_tail u).mpr fun i =>
      tf_mono (x i) (by
        have : IsIso (f.F.map (u.hom.app (tail i))) := (iso_iff _).mp h _
        exact .of_iso _), h⟩

lemma into_free (y : Free f Y)
    (g : (push a f).F.obj X ⟶ (push a f).F.obj Y)
    (m : X.ambient ⟶ Y.ambient) (e : f.F.map m = ambMap g) :
    ∃ u, (push a f).F.map u = g := by
  have van (i : V a) : X.embed i ≫ m ≫ Y.quo i = 0 := by
    apply TF.detect (y i) f.exact
    rw [f.F.map_comp,f.F.map_comp]
    erw [e, ← Category.assoc, ← app_embed g i]
    exact (Category.assoc ..).trans
      ((congrArg _ (((push a f).F.obj Y).ses_ambient i).comp_zero).trans comp_zero)
  obtain ⟨u,rfl⟩ := lift_ambient m van
  exact ⟨u,ambient_ext e⟩

lemma lift_free (h : IsLoc f.F) (y : Free f Y)
    (g : (push a f).F.obj X ⟶ (push a f).F.obj Y) :
    ∃ (Z : Flags a C) (j : Z ⟶ X) (u : Z ⟶ Y), Dense f j ∧
      (push a f).F.map u = (push a f).F.map j ≫ g := by
  obtain ⟨B,b,m,d,iso,w⟩ := h.lift (X := X.ambient) (Y := Y.ambient) (ambMap g)
  obtain ⟨Z,j,e,mono,r⟩ := sub_ambient X d
  obtain ⟨u,k⟩ := into_free y ((push a f).F.map j ≫ g) (e.hom ≫ m) (by
    change _ = f.F.map (ambMap j) ≫ ambMap g
    rw [f.F.map_comp, r, w, f.F.map_comp]
    exact (Category.assoc _ _ _).symm)
  exact ⟨_,j,u,dense_of_ambient mono (by rw [r,f.F.map_comp]; infer_instance),k⟩

lemma common [IsExact C] (h : IsLoc f.F)
    (g : (push a f).F.obj X ⟶ (push a f).F.obj Y) [IsIso g] :
    ∃ (Z : Flags a C) (j : Z ⟶ X) (u : Z ⟶ Y), Dense f j ∧ Dense f u ∧
      (push a f).F.map u = (push a f).F.map j ≫ g := by
  obtain ⟨Y',r,d,y⟩ := shrink h Y
  have := d.2
  obtain ⟨Z,j,u,e,k⟩ := lift_free h y (g ≫ inv ((push a f).F.map r))
  obtain ⟨W,b,p,t⟩ := shrink h Z

  have E : (push a f).F.map (b ≫ u ≫ r) = (push a f).F.map (b ≫ j) ≫ g := by simp [k]
  have := (p.comp e).2
  exact ⟨_,_,_,p.comp e,free_mono t (by rw [E]; infer_instance),E⟩

open CostructuredArrow

lemma paths_criterion {I J : Type} [SmallCategory I] [SmallCategory J]
    {M : Moves I} {N : Moves J} {F : I ⥤ J}
    [M.ok.IsMultiplicative]
    (iso : ∀ ⦃x y : J⦄ (g : x ⟶ y), N.ok g ↔ IsIso g)
    (p : M.Maps N F)
    (surj : ∀ y, ∃ x, Nonempty (F.obj x ≅ y))
    (pair : ∀ {x y} (g : F.obj x ⟶ F.obj y) [IsIso g],
      ∃ (z : I) (i : z ⟶ x) (j : z ⟶ y),
        M.ok i ∧ M.ok j ∧ F.map j = F.map i ≫ g)
    (equal : ∀ {x y} (u v : x ⟶ y), F.map u = F.map v →
      ∃ (z : I) (i : z ⟶ x), M.ok i ∧ i ≫ u = i ≫ v) :
    (chainsMap p).Qiso := by
  have : N.ok.IsMultiplicative := {
    id_mem _ := N.iso _
    comp_mem := by
      intros _ _ _ g t u v
      have := (iso _).mp u
      have := (iso _).mp v
      exact N.iso _ }
  apply chainsMap_qiso
  apply SC.quillenA
  intro d
  suffices IsCofiltered (CostructuredArrow (wideMap p) d) from
    SC.aug_qiso_of_cofiltered _ _
  have is (x : CostructuredArrow (wideMap p) d) : IsIso x.hom.hom :=
    (iso _).mp x.hom.2
  refine { nonempty := ?_, cone_objs := ?_, cone_maps := ?_ }

  · intro x y
    let a : F.obj x.left.obj ⟶ d.obj := x.hom.hom
    let b : F.obj y.left.obj ⟶ d.obj := y.hom.hom
    have : IsIso a := is x
    have : IsIso b := is y
    obtain ⟨z,i,j,m,n,e⟩ := pair (a ≫ inv b)
    refine ⟨CostructuredArrow.mk (S := wideMap p) (Y := (⟨z⟩ : M.Wide))
        ((wideMap p).map (show (⟨z⟩ : M.Wide) ⟶ x.left from ⟨i,m⟩) ≫ x.hom),
      homMk ⟨i,m⟩ rfl, homMk ⟨j,n⟩ (WideSubcategory.hom_ext _ ?_), trivial⟩
    change F.map j ≫ y.hom.hom = F.map i ≫ x.hom.hom
    erw [e,Category.assoc,Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro x y u v
    have e : F.map u.left.hom = F.map v.left.hom := by
      erw [← cancel_mono y.hom.hom]
      exact congrArg (·.hom) ((w u).trans (w v).symm)
    obtain ⟨z,i,m,k⟩ := equal _ _ e
    exact ⟨CostructuredArrow.mk (S := wideMap p) (Y := (⟨z⟩ : M.Wide))
        ((wideMap p).map (show (⟨z⟩ : M.Wide) ⟶ x.left from ⟨i,m⟩) ≫ x.hom),
      homMk ⟨i,m⟩ rfl,
      CostructuredArrow.hom_ext _ _ (WideSubcategory.hom_ext _ k)⟩

  · obtain ⟨x,⟨e⟩⟩ := surj d.obj
    exact ⟨CostructuredArrow.mk (S := wideMap p) (Y := (⟨x⟩ : M.Wide)) ⟨e.hom,N.iso e.hom⟩⟩

variable [IsExact C]

def kernelMoves (f : C ⟶ D) : Moves C := rising (.of_ext f.exact.null_ext)

omit [HasAllImages C] in
lemma mapsKernel (f : C ⟶ D) : (kernelMoves f).Maps (isos D) f.F := by
  rintro _ _ _ ⟨_,_,s,z⟩
  exact (s.null_iff_mono f.exact).mp z

omit [HasAllImages C] in
lemma dense_iff (u : X ⟶ Y) :
    ((kernelMoves f).flags a).ok u ↔ Dense f u := by
  constructor
  · intro h
    exact ⟨(mono_iff _).mpr (fun s => Up.mono (h s)),
      (iso_iff _).mpr fun s => mapsKernel f (h s)⟩
  · rintro ⟨m,i⟩ s
    obtain ⟨_,_,t⟩ := (mono_iff u).mp m s
    exact ⟨_,_,t,(t.null_iff_mono f.exact).mpr ((iso_iff _).mp i s)⟩

omit [HasAllImages C] in
local instance comp_dense : ((kernelMoves f).flags a).ok.IsMultiplicative where
  id_mem _ := ((kernelMoves f).flags a).iso _
  comp_mem _ _ m n := (dense_iff _).mpr (((dense_iff _).mp m).comp ((dense_iff _).mp n))

lemma paths_qiso (h : IsLoc f.F) (a) :
    (chainsMap (maps_flag f (mapsKernel f) a)).Qiso := by
  refine paths_criterion (fun _ _ g => (iso_iff g).symm) _
    (fun Y => lift_flag h Y) ?_ ?_
  · intro _ _ g _
    obtain ⟨_,_,_,d,e,w⟩ := common h g
    exact ⟨_,_,_,(dense_iff _).mpr d,(dense_iff _).mpr e,w⟩
  · intro _ _ _ _ e
    obtain ⟨_,_,d,k⟩ := equalize e
    exact ⟨_,_,(dense_iff _).mpr d,k⟩

end Loc

lemma kernel_zero {C D : PCat} (f : C ⟶ D) :
    k.map (incl (Null f.F)) ≫ k.map f = 0 := by
  rw [← k.map_comp]
  exact k_pointed.zero fun x => x.property

/-- Localization. -/
theorem localization {C D : PCat} [IsExact C] [IsExact D] [HasAllImages C]
    (f : C ⟶ D) (h : IsLoc f.F) :
    Cx.FiberSeq (k.map (incl (Null f.F))) (k.map f) (.ofEq (kernel_zero f)) := by
  have : IsExact (PCat.sub (Null f.F)) := f.exact.null_ext.isExact
  exact (Relative.rising_data (.of_ext f.exact.null_ext)).loc
    f (Loc.mapsKernel f) (fun x => x.property) (Loc.paths_qiso h)

/-! ## Assembling all but the split theorem -/

open Cx

lemma fiber_congr {A B D : Cx.{0}} {l s : A ⟶ B} {r t : B ⟶ D}
    {h : l ≫ r = 0} {g : s ≫ t = 0} (p : l = s) (q : r = t)
    (m : FiberSeq s t (.ofEq g)) : FiberSeq l r (.ofEq h) :=
  by subst s t; exact m

lemma model_loc
    {C : Type} [SmallCategory C] [Preadditive C] [Probes C] [IsExact C] [HasAllImages C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D] [IsExact D]
    {F : C ⥤ D} (h : IsLoc F) :
    FiberSeq (model.map (Null F).ι) (model.map F) (.ofEq (model.null_zero h.exact)) :=
  fiber_congr (model_map (.full_ι _)) (model_map h.exact)
    (localization (show PCat.of C ⟶ PCat.of D from ⟨_,h.exact⟩) h)

theorem ready (split : ∀ (C : PCat) [IsExact C], SplitExact C → ∀ i : ℤ,
    IsUniversal (C := C) ((kSigma C).H i)) :
    HasExactKModel :=
  ⟨{ toTraceK := model
     union_surj := fun P d c _ x => union_surj P d c x
     union_zero := union_zero
     resolution := fun {C} _ _ _ _ _ p => by
       rw [model_map (.full_ι _)]
       exact resolution (C := PCat.of C) p
     devissage := fun {C} _ _ _ _ _ _ p => by
       rw [model_map (.full_ι _)]
       exact devissage (C := PCat.of C) p
     localization := fun h => model_loc h
     boundary := fun {C} _ _ _ _ _ {D} _ _ _ _ _ {E} _ _ _ _ {_} h {_ _} g q u v s e he _ _ d x =>
       Boundary.formula
         (C := PCat.of C) (D := PCat.of D) (E := PCat.of E)
         (f := ⟨_,h.exact⟩) (g := ⟨_,g⟩) (Q := ⟨_,q⟩) (u := u) (v := v)
         model.toAdditiveK s (model_loc h) e he d x
     split := fun {C} _ _ _ _ => split (PCat.of C) }⟩

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
