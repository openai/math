module

public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! # Local-point tests

* In SFT over a locally Noetherian scheme, points valued in local rings
  fully faithfully embed into presheaves, if tested naturally against all
  maps (not just local homomorphisms). See `SFT.Hom.ofLocalPt`.

  Idea: spread the operation on a single stalk point to a neighborhood.
  After shrinking so the stalk is schematically dense in the neighborhood,
  agrees on all local points there by separatedness.

* Isomorphisms among qc or lfp maps, and certain other properties, can be tested on local points.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X Y Z S : Scheme.{u}}

/-! ## Separated target and dense maps -/


lemma IsSchemeTheoreticallyDominant.of_precomp (p : X ⟶ Y) (q : Y ⟶ Z)
    (h : IsSchemeTheoreticallyDominant (p ≫ q)) : IsSchemeTheoreticallyDominant q :=
  ⟨bot_unique ((p.le_ker_comp q).trans_eq h.ker_eq_bot)⟩

lemma ext_of_dense {f g : X ⟶ Y} (s : Y ⟶ S) [IsSeparated s] (w : f ≫ s = g ≫ s)
    (p : Z ⟶ X) [IsSchemeTheoreticallyDominant p] (e : p ≫ f = p ≫ g) : f = g := by
  let i := pullback.lift f g w
  let d := pullback.diagonal s
  have w' : p ≫ i = (p ≫ f) ≫ d := by
    apply pullback.hom_ext <;> simp [i, d, pullback.lift_fst, pullback.lift_snd, e]
  have := IsSchemeTheoreticallyDominant.of_precomp (pullback.lift _ _ w') (pullback.fst i d)
    (by rw [pullback.lift_fst]; infer_instance)
  have := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (pullback.fst i d).ker_eq_bot
  rw [← cancel_epi (pullback.fst i d)]
  have e₁ := pullback.condition_assoc (f := i) (g := d) (pullback.fst s s)
  have e₂ := pullback.condition_assoc (f := i) (g := d) (pullback.snd s s)
  simp only [i, d, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
    pullback.diagonal_snd] at e₁ e₂
  exact e₁.trans e₂.symm


lemma dense_specMap {A B : CommRingCat.{u}} (f : A ⟶ B) (hf : Function.Injective f) :
    IsSchemeTheoreticallyDominant (Spec.map f) := by
  have h : Function.Injective (Spec.map f).appTop := by
    intro x y e
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).injective
    apply hf
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_naturality,
      CommRingCat.comp_apply, CommRingCat.comp_apply, e]
  constructor
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply]
  exact (RingHom.injective_iff_ker_eq_bot _).mp h

lemma dense_stalk (x : X) {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U)
    (h : Function.Injective (X.presheaf.germ U x hx)) :
    IsSchemeTheoreticallyDominant (U.fromSpecStalkOfMem x hx) := by
  rw [← Category.comp_id (U.fromSpecStalkOfMem x hx), ← hU.isoSpec.hom_inv_id,
    ← Category.assoc, hU.isoSpec_hom, U.fromSpecStalkOfMem_toSpecΓ]
  have := dense_specMap _ h
  infer_instance


/-! ## Local Yoneda -/

set_option backward.isDefEq.respectTransparency false in
instance flat_fromSpecStalk (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have h := hU.isLocalization_stalk ⟨x, hx⟩
  have : Flat (Spec.map (X.presheaf.germ U x hx)) :=
    Flat.SpecMap_iff.mpr (@IsLocalization.flat _ _ _ _ (X.presheaf.germ U x hx).hom.toAlgebra _ h)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  infer_instance

instance (x : X) : Flat (X.ptOs x).hom := flat_fromSpecStalk x

namespace Scheme

variable (F : ∀ {A : Type u} [CommRing A] [IsLocalRing A], X.pt A → Y.pt A)
  (hF : ∀ {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (x : X.pt A) (f : A →+* B), F (x.map f) = (F x).map f)
  (s : X ⟶ S) (t : Y ⟶ S)
  (hFt : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A), t.pt (F x) = s.pt x)

include hF in
private lemma F_hom_pt {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (x : X.pt A) (z : (Sp A).pt B) : (F x).hom.pt z = F (x.hom.pt z) := by
  obtain ⟨f, rfl⟩ := Sp.ptEquiv.symm.surjective z
  exact (hF x f).symm

include hF hFt
variable [IsSeparated t]


/-- Test that a map g to Y agrees with F on all local points by testing
on a schematically dense cover. -/
lemma localPt_eq_of_dense {W : Scheme.{u}} (q : Z ⟶ X) (g : Z ⟶ Y)
    (hg : g ≫ t = q ≫ s) (p : W ⟶ Z) [QuasiCompact p] [IsSchemeTheoreticallyDominant p]
    (hp : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (w : W.pt A),
      g.pt (p.pt w) = F (q.pt (p.pt w))) :
    ∀ {A : Type u} [CommRing A] [IsLocalRing A] (z : Z.pt A), g.pt z = F (q.pt z) := by
  have enough (i : Z) : g.pt (Z.ptOs i) = F (q.pt (Z.ptOs i)) := by
    have e : t.pt (g.pt (Z.ptOs i)) = t.pt (F (q.pt (Z.ptOs i))) := by
      rw [hFt, ← pt.pt_comp, ← pt.pt_comp, hg]
    apply pt.ext
    refine ext_of_dense t (congrArg pt.hom e) (pullback.snd p (Z.ptOs i).hom) ?_
    apply Hom.ext_local_pt
    intro A _ _ z
    rw [pt.pt_comp, pt.pt_comp, F_hom_pt F hF, pt.hom_pt, pt.hom_pt,
      pt.pt_comp, pt.pt_comp, ← (IsPullback.of_hasPullback _ _).pt_comm]
    exact hp _
  intro A _ _ z
  obtain ⟨i, f, rfl⟩ : ∃ i f, (Z.ptOs i).map f = z := ⟨_, _, z.ptOs_map_evalOs⟩
  rw [pt.pt_map, pt.pt_map, hF, enough]


variable [LocallyOfFiniteType t] [X.IsGermInjective]

private lemma exists_localPt_near (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ g : U.toScheme ⟶ Y,
      ∀ {A : Type u} [CommRing A] [IsLocalRing A] (z : U.toScheme.pt A),
        g.pt z = F (U.ι.pt z) := by
  obtain ⟨V, hx, g, hg, hg'⟩ := spread_out_of_isGermInjective' s t (x := x)
    (F (X.ptOs x)).hom (congrArg pt.hom (hFt (X.ptOs x)))
  obtain ⟨U, hx', hU, le, h⟩ := X.exists_le_and_germ_injective x V hx
  have : IsAffine U := hU
  have := dense_stalk x hU hx' h
  have eq : U.fromSpecStalkOfMem x hx' ≫ X.homOfLE le = V.fromSpecStalkOfMem x hx := by
    rw [← cancel_mono V.ι]
    simp
  refine ⟨U, hx', X.homOfLE le ≫ g, ?_⟩
  refine localPt_eq_of_dense F hF s t hFt _ _ (by
    rw [Category.assoc, hg', X.homOfLE_ι_assoc]) (U.fromSpecStalkOfMem x hx') ?_
  intro A _ _ z
  rw [← pt.pt_comp, ← Category.assoc, eq, ← hg, ← pt.pt_comp,
    U.fromSpecStalkOfMem_ι]
  exact F_hom_pt F hF _ _


lemma exists_hom_of_localPt :
    ∃ f : X ⟶ Y, ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A),
      f.pt x = F x := by
  choose U hU h using exists_localPt_near F hF s t hFt
  exact exists_localPt_of_cover F (X.openCoverOfIsOpenCover U
    (top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩))) h

end Scheme

namespace SFT

variable [IsLocallyNoetherian S] {D E : SFT S}
  (F : ∀ {A : Type u} [CommRing A] [IsLocalRing A] {s : S.pt A}, D.pt s → E.pt s)
  (hF : ∀ {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {s : S.pt A} (x : D.pt s) (f : A →+* B), F (x.map f) = (F x).map f)
include hF

lemma exists_hom_of_localPt :
    ∃ f : D ⟶ E, ∀ {A : Type u} [CommRing A] [IsLocalRing A] {s : S.pt A} (x : D.pt s),
      f.pt x = F x := by
  have := LocallyOfFiniteType.isLocallyNoetherian D.π
  obtain ⟨f, hf⟩ := Scheme.exists_hom_of_localPt (fun x => (F ⟨x, rfl⟩).val) (by
    intro A B _ _ _ _ x g
    exact (fiberwise_congr F rfl).trans (congrArg Subtype.val (hF ⟨x, rfl⟩ g)))
    D.π E.π (fun x => (F _).property)

  have e : f ≫ E.π = D.π := by
    apply Scheme.Hom.ext_local_pt
    intro A _ _ x
    rw [Scheme.pt.pt_comp, hf]
    exact (F _).property
  exact ⟨⟨f, e⟩, fun x =>
    Subtype.ext ((hf x.val).trans (fiberwise_congr F rfl))⟩

def Hom.ofLocalPt : D ⟶ E := (exists_hom_of_localPt F hF).choose

@[simp] lemma Hom.ofLocalPt_pt {A : Type u} [CommRing A] [IsLocalRing A]
    {s : S.pt A} (x : D.pt s) : (Hom.ofLocalPt @F @hF).pt x = F x :=
  (exists_hom_of_localPt F hF).choose_spec x

end SFT

/-! ## Open immersion test -/

namespace Scheme.Hom

variable (f : X ⟶ Y)

lemma surjective_of_localPt
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A],
      Function.Surjective (f.pt : X.pt A → _)) :
    Surjective f := by
  constructor
  intro y
  obtain ⟨x, e⟩ := h (Y.ptOs y)
  exact ⟨x.support, (congrArg Scheme.pt.support e).trans (Scheme.pt.support_ptOs y)⟩

variable [Mono f]

lemma mapOs_bijective (x : X)
    (h : Y.ptOs (f x) ∈ Set.range f.pt) :
    Function.Bijective (f.mapOs x) := by
  obtain ⟨z, hz⟩ := h

  have e : z.support = x :=
    f.injective ((congrArg Scheme.pt.support hz).trans (Scheme.pt.support_ptOs _))
  have h₁ : (z.evalOs' x e).comp (f.mapOs x) = RingHom.id _ := by
    apply Scheme.ptOs_map_injective
    rw [Scheme.pt.map_id, ← Scheme.pt.map_map, ← Scheme.pt_ptOs, ← Scheme.pt.pt_map,
      Scheme.pt.ptOs_map_evalOs', hz]
  have h₂ : (f.mapOs x).comp (z.evalOs' x e) = RingHom.id _ := by
    apply Scheme.ptOs_map_injective
    rw [Scheme.pt.map_id, ← Scheme.pt.map_map, Scheme.pt.ptOs_map_evalOs']
    apply f.pt_injective
    rw [Scheme.pt.pt_map, hz, Scheme.pt_ptOs]
  exact ⟨Function.LeftInverse.injective (g := z.evalOs' x e) (RingHom.congr_fun h₁),
    fun a => ⟨_, RingHom.congr_fun h₂ a⟩⟩

lemma flat_of_ptOs (h : ∀ x : X, Y.ptOs (f x) ∈ Set.range f.pt) :
    Flat f :=
  (Flat.iff_flat_stalkMap _).mpr fun x => .of_bijective (f.mapOs_bijective x (h x))

lemma isOpenImmersion_of_ptOs [LocallyOfFinitePresentation f]
    (h : ∀ x : X, Y.ptOs (f x) ∈ Set.range f.pt) :
    IsOpenImmersion f :=
  have := f.flat_of_ptOs h
  IsOpenImmersion.of_flat_of_mono f


end Scheme.Hom

namespace Scheme.Hom
variable (f : X ⟶ Y)

lemma isIso_of_localPt_of_qc_or_lfp
    (hf : QuasiCompact f ∨ LocallyOfFinitePresentation f)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A], Function.Bijective (f.pt : X.pt A → _)) :
    IsIso f := by
  have := f.surjective_of_localPt (fun _ => h.surjective _)
  have := f.mono_of_localPt (fun e => h.injective e)
  have := f.flat_of_ptOs fun _ => h.surjective _
  rcases hf with hf|hf
  · exact Flat.isIso_of_surjective_of_mono f
  · exact (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨IsOpenImmersion.of_flat_of_mono f, inferInstance⟩

lemma isIso_of_localPt [QuasiCompact f]
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A], Function.Bijective (f.pt : X.pt A → _)) :
    IsIso f :=
  f.isIso_of_localPt_of_qc_or_lfp (.inl inferInstance) h

lemma lifts_of_localPt_of_qc_or_lfp [Mono f]
    (hf : QuasiCompact f ∨ LocallyOfFinitePresentation f) (g : Z ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (z : Z.pt A), g.pt z ∈ Set.range f.pt) :
    ∃ l : Z ⟶ X, l ≫ f = g := by
  have : IsIso (pullback.snd f g) := by
    apply isIso_of_localPt_of_qc_or_lfp
    · rcases hf with hf|hf
      · exact .inl inferInstance
      · exact .inr inferInstance

    intro A _ _
    refine ⟨pt_injective _, fun z => ?_⟩
    obtain ⟨x, hx⟩ := h z
    exact ⟨_, (IsPullback.of_hasPullback f g).ptLift_snd x z hx⟩
  exact ⟨inv (pullback.snd f g) ≫ pullback.fst f g, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

lemma lifts_of_localPt [Mono f] [QuasiCompact f] (g : Z ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (z : Z.pt A), g.pt z ∈ Set.range f.pt) :
    ∃ l : Z ⟶ X, l ≫ f = g :=
  f.lifts_of_localPt_of_qc_or_lfp (.inl inferInstance) g h

/-! Test pullbacks: for `p : Z → X`, `q : Z → Y`, `a : X → S`, `b : Y → S`,
it suffices that `p` is qc and `b` is quasi-separated.
-/


end Scheme.Hom

end AlgebraicGeometry

open AlgebraicGeometry

namespace CategoryTheory.IsPullback

universe u

lemma of_localPt {X Y Z S : Scheme.{u}} {p : Z ⟶ X} {q : Z ⟶ Y}
    {a : X ⟶ S} {b : Y ⟶ S}
    [QuasiCompact p] [QuasiSeparated b] (w : p ≫ a = q ≫ b)
    (inj : ∀ {R : Type u} [CommRing R] [IsLocalRing R] {z z' : Z.pt R},
      p.pt z = p.pt z' → q.pt z = q.pt z' → z = z')
    (surj : ∀ {R : Type u} [CommRing R] [IsLocalRing R] (x : X.pt R) (y : Y.pt R),
      a.pt x = b.pt y → ∃ z, p.pt z = x ∧ q.pt z = y) :
    IsPullback p q a b := by
  have h := of_hasPullback a b
  have : QuasiCompact (h.lift p q w) :=
    have : QuasiCompact (h.lift p q w ≫ pullback.fst a b) := by rw [h.lift_fst]; infer_instance
    QuasiCompact.of_comp _ (pullback.fst a b)
  have : IsIso (h.lift p q w) := Scheme.Hom.isIso_of_localPt _ (by
    intro R _ _
    exact h.lift_pt_bijective w inj surj)
  exact of_iso_pullback ⟨w⟩ (asIso (h.lift p q w)) (h.lift_fst ..) (h.lift_snd ..)

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.SFT
universe u
variable {S T : Scheme.{u}} {X Y Z : SFT S}


lemma Hom.isIso_of_localPt (f : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (s : S.pt A),
      Function.Bijective (f.pt : X.pt s → _)) :
    IsIso f :=
  have := f.hom.isIso_of_localPt (by intro _ _ _; exact f.bijective_pt_of_fiberwise h)
  isIso_of_hom f

lemma Hom.lifts_of_localPt (f : X ⟶ Y) [Mono f.hom] (g : Z ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] {s : S.pt A} (z : Z.pt s),
      g.pt z ∈ Set.range f.pt) :
    ∃ l : Z ⟶ X, l ≫ f = g := by
  obtain ⟨l, hl⟩ := f.hom.lifts_of_localPt g.hom (by
    intro A _ _ z
    obtain ⟨x, hx⟩ := h ⟨z, rfl⟩
    exact ⟨_, congrArg Subtype.val hx⟩)
  exact ⟨⟨l, by rw [← f.over, ← Category.assoc, hl, g.over]⟩, Hom.ext hl⟩


/-! ## Recognize base change by points -/

variable {Y' : SFT T} {u : S ⟶ T}

lemma exists_cart_of_bijective (f : X.X ⟶ Y'.X)
    (F : ∀ {A : Type u} [CommRing A] [IsLocalRing A] {s : S.pt A},
      X.pt s → Y'.pt (u.pt s))
    (hf : ∀ {A : Type u} [CommRing A] [IsLocalRing A] {s : S.pt A} (x : X.pt s),
      f.pt x.val = (F x).val)
    (hb : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (s : S.pt A),
      Function.Bijective (F (s := s))) :
    ∃ c : Cart u X Y', c.hom = f := by
  refine ⟨⟨f, IsPullback.flip (IsPullback.of_localPt ?_ ?_ ?_)⟩, rfl⟩
  · apply Scheme.Hom.ext_local_pt
    intro A _ _ x
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, hf ⟨x, rfl⟩]
    exact (F _).property.symm
  · intro A _ _ x y h h'
    exact congrArg Subtype.val
      ((hb _).injective (a₁ := ⟨x, rfl⟩) (a₂ := ⟨y, h.symm⟩) (Subtype.ext
        ((hf ⟨x, rfl⟩).symm.trans (h'.trans (hf ⟨y, h.symm⟩)))))
  · intro A _ _ s y h
    obtain ⟨x, hx⟩ := (hb s).surjective ⟨y, h.symm⟩
    exact ⟨_, x.property, (hf x).trans (congrArg Subtype.val hx)⟩


lemma exists_cart_of_localPt [X.X.IsGermInjective]
    (F : ∀ {A : Type u} [CommRing A] [IsLocalRing A] {s : S.pt A},
      X.pt s → Y'.pt (u.pt s))
    (hn : ∀ {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      {s : S.pt A} (x : X.pt s) (g : A →+* B),
      (F (x.map g)).val = (F x).val.map g)
    (hb : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (s : S.pt A),
      Function.Bijective (F (s := s))) :
    ∃ c : Cart u X Y', ∀ {A : Type u} [CommRing A] [IsLocalRing A] {s : S.pt A}
      (x : X.pt s), c.pt x = F x := by
  have hfib {A : Type u} [CommRing A] [IsLocalRing A] {s : S.pt A} (x : X.pt s) :
      (F ⟨x.val, rfl⟩).val = (F x).val := by
    rcases x with ⟨_, hx⟩
    subst s
    rfl
  obtain ⟨f, hf⟩ := Scheme.exists_hom_of_localPt (fun x => (F ⟨x, rfl⟩).val)
    (fun x g => (hfib _).trans (hn ⟨x, rfl⟩ g))
    (X.π ≫ u) Y'.π (fun x => (F _).property.trans (Scheme.pt.pt_comp ..).symm)

  obtain ⟨c, rfl⟩ := exists_cart_of_bijective f F
    (fun x => (hf _).trans (hfib x)) hb
  exact ⟨c, fun x => Subtype.ext ((hf _).trans (hfib x))⟩

end AlgebraicGeometry.SFT
