module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic

/-!
# Left lifting against integral morphisms

For use in proper base change and comparison. We formulate the main
property of normalization needed here, and deduce its stability under
smooth pullback from Mathlib's normalization theorem. Examples:

* If `f` has `IntegralLLP`, the codomain's ring of global sections embeds
  in the domain's, with integrally closed image.
* Clopens and (finite-valued) locally constant functions correspond on
  domain and codomain.

Also, idempotent/clopen correspondence for arbitrary schemes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {X Y Z : Scheme.{u}}

/-- Left lifting property against integral morphisms. In the qcqs case this
says the codomain is already relatively normal in the domain. -/
def IntegralLLP (f : X ⟶ Y) : Prop :=
  MorphismProperty.llp (@IsIntegralHom) f

namespace IntegralLLP

variable {f : X ⟶ Y}

set_option backward.isDefEq.respectTransparency.types false in
theorem comp {g : Y ⟶ Z} (hf : IntegralLLP f) (hg : IntegralLLP g) :
    IntegralLLP (f ≫ g) :=
  (MorphismProperty.llp (@IsIntegralHom)).comp_mem _ _ hf hg

theorem of_isIso (f : X ⟶ Y) [IsIso f] : IntegralLLP f :=
  MorphismProperty.llp_of_isIso _ _

theorem lift (hf : IntegralLLP f) {V W : Scheme.{u}} {i : V ⟶ W} [IsIntegralHom i]
    {a : X ⟶ V} {b : Y ⟶ W} (h : a ≫ i = f ≫ b) :
    ∃ g, f ≫ g = a ∧ g ≫ i = b := by
  have := hf i inferInstance
  have sq : CommSq a f i b := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

theorem mk (h : ∀ {Z : Scheme.{u}} (i : Z ⟶ Y) [IsIntegralHom i]
    (a : X ⟶ Z), a ≫ i = f → ∃ g, f ≫ g = a ∧ g ≫ i = 𝟙 _) :
    IntegralLLP f := by
  intro V W i hi
  constructor
  intro a b sq
  obtain ⟨g, hg, hg'⟩ := h (pullback.snd i b) (pullback.lift a f sq.w) (pullback.lift_snd ..)
  exact ⟨⟨⟨g ≫ pullback.fst .., by rw [← Category.assoc, hg]; exact pullback.lift_fst ..,
    by rw [Category.assoc, pullback.condition, ← Category.assoc, hg', Category.id_comp]⟩⟩⟩

section

variable (f) [QuasiCompact f] [QuasiSeparated f]

theorem toNormalization : IntegralLLP f.toNormalization := by
  apply mk
  intro Z i hi a ha
  have e : f = a ≫ i ≫ f.fromNormalization := by
    rw [← Category.assoc, ha, Scheme.Hom.toNormalization_fromNormalization]
  refine ⟨f.normalizationDesc _ _ e, f.toNormalization_normalizationDesc .., ?_⟩
  apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
  · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, ha, Category.comp_id]
  · rw [Category.assoc, Scheme.Hom.normalizationDesc_comp]
  · rw [Category.id_comp]

theorem iff_isIso : IntegralLLP f ↔ IsIso f.fromNormalization := by
  constructor
  · intro h
    obtain ⟨g, hg, hg'⟩ := h.lift (a := f.toNormalization)
      (i := f.fromNormalization) (b := 𝟙 _) (by simp)
    refine ⟨g, ?_, hg'⟩
    apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization <;> simp [hg, hg']
  · intro h
    exact f.toNormalization_fromNormalization ▸
      (toNormalization f).comp (of_isIso f.fromNormalization)

variable {f}

theorem pullback_snd (h : IntegralLLP f) (p : Z ⟶ Y) [Smooth p] :
    IntegralLLP (pullback.snd f p) := by
  rw [iff_isIso] at h ⊢
  rw [← f.normalizationPullback_snd p]
  infer_instance

theorem base_change (h : IntegralLLP f) {W : Scheme.{u}} {i : W ⟶ X} {f' : W ⟶ Z}
    {p : Z ⟶ Y} [Smooth p] (sq : IsPullback i f' f p) :
    IntegralLLP f' := by
  rw [← sq.isoPullback_hom_snd]
  exact (of_isIso _).comp (h.pullback_snd p)

end

theorem lifting_appTop (h : IntegralLLP f) {A B : CommRingCat.{u}} (i : A ⟶ B)
    (hi : i.hom.IsIntegral) : HasLiftingProperty i f.appTop :=
  ((ΓSpec.adjunction.hasLiftingProperty_iff f i.op).mpr
    (h (Spec.map i) (IsIntegralHom.SpecMap_iff.mpr hi))).unop

private theorem ic_of_lifting (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (h : ∀ {B : CommRingCat.{u}} (i : CommRingCat.of R ⟶ B), i.hom.IsIntegral →
      HasLiftingProperty i (CommRingCat.ofHom (algebraMap R S))) :
    IsIntegrallyClosedIn R S := by
  let T := integralClosure R S
  let i := CommRingCat.ofHom (algebraMap R T)
  have := h i (algebraMap_isIntegral_iff.mpr inferInstance)
  have sq : CommSq (𝟙 _) i (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom T.val.toRingHom) := ⟨by rw [Category.id_comp]; rfl⟩
  constructor
  · intro x y hxy
    have linv (r : R) : sq.lift (i r) = r :=
      ConcreteCategory.congr_hom sq.fac_left r
    rw [← linv x, ← linv y, show i x = i y from Subtype.ext hxy]
  · intro x
    constructor
    · intro hx
      let y : T := ⟨x, hx⟩
      exact ⟨sq.lift y, ConcreteCategory.congr_hom sq.fac_right y⟩
    · rintro ⟨y, rfl⟩
      exact isIntegral_algebraMap

theorem ic_appTop (h : IntegralLLP f) :
    letI := f.appTop.hom.toAlgebra
    IsIntegrallyClosedIn Γ(Y, ⊤) Γ(X, ⊤) :=
  letI := f.appTop.hom.toAlgebra
  ic_of_lifting _ _ (fun i hi => h.lifting_appTop i hi)

/-- Fully faithful functors reflect lifting. -/
private theorem reflect {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {A B U V : C} {i : A ⟶ B} {p : U ⟶ V}
    (h : HasLiftingProperty (F.map i) (F.map p)) : HasLiftingProperty i p := by
  constructor
  intro a b sq
  refine ⟨⟨⟨F.preimage (sq.map F).lift, ?_, ?_⟩⟩⟩ <;>
    apply F.map_injective <;> rw [F.map_comp, F.map_preimage]
  · exact (sq.map F).fac_left
  · exact (sq.map F).fac_right

theorem lifting_spec {A B U V : CommRingCat.{u}} {p : U ⟶ V}
    (h : IntegralLLP (Spec.map p)) (i : A ⟶ B) (hi : i.hom.IsIntegral) :
    HasLiftingProperty i p :=
  (reflect Scheme.Spec (i := p.op) (p := i.op)
    (h (Spec.map i) (IsIntegralHom.SpecMap_iff.mpr hi))).unop

theorem ic_sp {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (h : IntegralLLP (Sp.map (algebraMap R S))) :
    IsIntegrallyClosedIn R S :=
  ic_of_lifting _ _ (fun i hi => lifting_spec h i hi)

theorem restrict [QuasiCompact f] [QuasiSeparated f] (h : IntegralLLP f) (U : Y.Opens) :
    IntegralLLP (f ∣_ U) :=
  h.base_change (isPullback_morphismRestrict f U).flip

private theorem cancel_iso {C : Type*} [Category* C] {A B U V W : C}
    {i : A ⟶ B} {p : U ⟶ V} {e : V ⟶ W} [IsIso e]
    (h : HasLiftingProperty i (p ≫ e)) : HasLiftingProperty i p := by
  rw [show p = (p ≫ e) ≫ inv e by simp]
  infer_instance

theorem lifting_app [QuasiCompact f] [QuasiSeparated f] (h : IntegralLLP f) (V : Y.Opens)
    {A B : CommRingCat.{u}} (i : A ⟶ B) (hi : i.hom.IsIntegral) :
    HasLiftingProperty i (f.app V) := by
  have := (h.restrict V).lifting_appTop i hi
  rw [morphismRestrict_appTop] at this
  rw [← show V.ι ''ᵁ ⊤ = V by simp]
  refine @cancel_iso _ _ _ _ _ _ _ _ _ _ ?_ this
  exact Functor.map_isIso _ _

theorem ic_app [QuasiCompact f] [QuasiSeparated f] (h : IntegralLLP f) (V : Y.Opens) :
    letI := (f.app V).hom.toAlgebra
    IsIntegrallyClosedIn Γ(Y, V) Γ(X, f ⁻¹ᵁ V) :=
  letI := (f.app V).hom.toAlgebra
  ic_of_lifting _ _ (fun i hi => h.lifting_app V i hi)

end IntegralLLP

namespace SchemeIdempotent

/-! ### Binary gluing -/

variable {U V W : X.Opens}

theorem section_square (h : U ⊔ V = W) :
    IsPullback (X.presheaf.map (homOfLE (h ▸ le_sup_left : U ≤ W)).op)
      (X.presheaf.map (homOfLE (h ▸ le_sup_right : V ≤ W)).op)
      (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
      (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) := by
  subst W
  exact IsPullback.of_isLimit (TopCat.Sheaf.isLimitPullbackCone X.sheaf U V)

theorem glue (h : U ⊔ V = ⊤) {a : Γ(X, U)} {b : Γ(X, V)}
    (hab : X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b) :
    ∃ z : Γ(X, ⊤), X.presheaf.map (homOfLE le_top).op z = a ∧
      X.presheaf.map (homOfLE le_top).op z = b :=
  ((Types.isPullback_iff ..).mp ((section_square h).map (forget _))).2.2 a b hab

theorem section_ext (h : U ⊔ V = ⊤) {x y : Γ(X, ⊤)}
    (hU : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x =
      X.presheaf.map (homOfLE le_top).op y)
    (hV : X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x =
      X.presheaf.map (homOfLE le_top).op y) : x = y :=
  ((Types.isPullback_iff ..).mp ((section_square h).map (forget _))).2.1 x y ⟨hU, hV⟩

/-! ### Idempotents -/

variable {e e' : Γ(X, ⊤)}

/-- In a local ring. -/
theorem dichotomy {R : Type*} [CommRing R] [IsLocalRing R] {r : R}
    (hr : IsIdempotentElem r) : r = 0 ∨ r = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with h | h
  · exact Or.inr (h.mul_left_cancel (hr.eq.trans (mul_one _).symm))
  · left
    apply h.mul_left_cancel
    rw [sub_mul, one_mul, hr.eq, sub_self, mul_zero]

open Classical in
theorem germ (he : IsIdempotentElem e) (x : X) :
    (X.presheaf.germ ⊤ x trivial).hom e =
      if x ∈ X.basicOpen e then 1 else 0 := by
  simp only [show x ∈ X.basicOpen e ↔ IsUnit ((X.presheaf.germ ⊤ x trivial).hom e) from
    X.mem_basicOpen e x trivial]
  rcases dichotomy (he.map (X.presheaf.germ ⊤ x trivial).hom) with h|h <;> simp [h]

theorem ext (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : X.basicOpen e = X.basicOpen e') : e = e' := by
  refine TopCat.Presheaf.section_ext X.sheaf ⊤ e e' ?_
  intro x hx
  change (X.presheaf.germ ⊤ x hx).hom e = (X.presheaf.germ ⊤ x hx).hom e'
  rw [germ he, germ he', h]

theorem clopen (he : IsIdempotentElem e) : IsClopen (X.basicOpen e : Set X) := by
  refine ⟨isOpen_compl_iff.mp ?_, (X.basicOpen e).isOpen⟩
  have : (X.basicOpen e : Set X)ᶜ = X.basicOpen (1 - e) := by
    ext x
    change x ∉ X.basicOpen e ↔ x ∈ X.basicOpen (1 - e)
    rw [X.mem_basicOpen (U := ⊤) (1 - e) x trivial]
    change _ ↔ IsUnit ((X.presheaf.germ ⊤ x trivial).hom (1 - e))
    rw [map_sub, map_one, germ he]
    split <;> simp [*]
  rw [this]
  exact (X.basicOpen _).isOpen

theorem exists_of_clopen {s : Set X} (hs : IsClopen s) :
    ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧ (X.basicOpen e : Set X) = s := by
  let U : X.Opens := ⟨s, hs.isOpen⟩
  let V : X.Opens := ⟨sᶜ, hs.compl.isOpen⟩
  have h : U ⊔ V = ⊤ := SetLike.coe_injective (Set.union_compl_self s)
  have : Subsingleton Γ(X, U ⊓ V) := by
    rw [show U ⊓ V = ⊥ from SetLike.coe_injective (Set.inter_compl_self s)]
    infer_instance
  obtain ⟨e, he, he'⟩ := glue h (a := 1) (b := 0) (Subsingleton.elim ..)
  refine ⟨e, section_ext h ?_ ?_, ?_⟩
  · rw [map_mul, he, one_mul]
  · rw [map_mul, he', zero_mul]
  · have : X.basicOpen e = U := by
      calc
        _ = U ⊓ X.basicOpen e ⊔ V ⊓ X.basicOpen e := by
          rw [← inf_sup_right, h, top_inf_eq]
        _ = U := by
          rw [← X.basicOpen_res e (homOfLE le_top).op,
            ← X.basicOpen_res e (homOfLE le_top).op, he, he',
            X.basicOpen_one, X.basicOpen_zero, sup_bot_eq]
    rw [this]
    rfl

theorem preconnected_iff (X : Scheme.{u}) :
    PreconnectedSpace X ↔
      ∀ e : Γ(X, ⊤), IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro h e he
    rcases h _ (clopen he) with h0 | h1
    · left
      apply ext he .zero
      rw [X.basicOpen_zero]
      exact SetLike.coe_injective h0
    · right
      apply ext he .one
      rw [X.basicOpen_one]
      exact SetLike.coe_injective h1
  · intro h s hs
    obtain ⟨e, he, rfl⟩ := exists_of_clopen hs
    rcases h e he with rfl|rfl
    · left; rw [X.basicOpen_zero]; rfl
    · right; rw [X.basicOpen_one]; rfl

end SchemeIdempotent

namespace IntegralLLP
variable {f : X ⟶ Y}

theorem appTop_injective (h : IntegralLLP f) :
    Function.Injective f.appTop.hom :=
  letI := f.appTop.hom.toAlgebra
  have := h.ic_appTop
  IsIntegralClosure.algebraMap_injective Γ(Y, ⊤) Γ(Y, ⊤) Γ(X, ⊤)

private theorem integral_idempotent (R : Type*) [CommRing R]
    {S : Type*} [CommRing S] [Algebra R S] {e : S} (he : IsIdempotentElem e) :
    _root_.IsIntegral R e := by
  refine ⟨_, Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
  simp [mul_sub, he.eq]

theorem exists_idempotent (h : IntegralLLP f) {e : Γ(X, ⊤)} (he : IsIdempotentElem e) :
    ∃ e' : Γ(Y, ⊤), IsIdempotentElem e' ∧ f.appTop.hom e' = e := by
  let := f.appTop.hom.toAlgebra
  have := h.ic_appTop
  obtain ⟨e', he'⟩ :=
    IsIntegrallyClosedIn.isIntegral_iff.mp (integral_idempotent Γ(Y, ⊤) he)
  change f.appTop.hom e' = e at he'
  exact ⟨e', h.appTop_injective (by rw [map_mul, he', he.eq]), he'⟩

theorem clopen_surj (h : IntegralLLP f) {s : Set X} (hs : IsClopen s) :
    ∃ t : Set Y, IsClopen t ∧ f ⁻¹' t = s := by
  obtain ⟨e, he, rfl⟩ := SchemeIdempotent.exists_of_clopen hs
  obtain ⟨e', he', rfl⟩ := h.exists_idempotent he
  exact ⟨_, SchemeIdempotent.clopen he', congrArg SetLike.coe (f.preimage_basicOpen e')⟩

theorem clopen_inj (h : IntegralLLP f) {t t' : Set Y} (ht : IsClopen t) (ht' : IsClopen t')
    (e : f ⁻¹' t = f ⁻¹' t') : t = t' := by
  obtain ⟨a, ha, rfl⟩ := SchemeIdempotent.exists_of_clopen ht
  obtain ⟨a', ha', rfl⟩ := SchemeIdempotent.exists_of_clopen ht'
  have ee : f ⁻¹ᵁ Y.basicOpen a = f ⁻¹ᵁ Y.basicOpen a' := SetLike.coe_injective e
  rw [f.preimage_basicOpen, f.preimage_basicOpen] at ee
  rw [h.appTop_injective
    (SchemeIdempotent.ext (ha.map f.appTop.hom) (ha'.map f.appTop.hom) ee)]

theorem lc_injective (h : IntegralLLP f) {M : Type*} {a b : LocallyConstant Y M}
    (e : ∀ x, a (f x) = b (f x)) : a = b := by
  ext y
  have ee := h.clopen_inj (a.isLocallyConstant.isClopen_fiber (b y))
    (b.isLocallyConstant.isClopen_fiber (b y)) (by ext; simp [e])
  exact (Set.ext_iff.mp ee y).mpr rfl

theorem lc_surjective (h : IntegralLLP f) {M : Type*} [Finite M]
    (a : LocallyConstant X M) :
    ∃ b : LocallyConstant Y M, ∀ x, b (f x) = a x := by
  choose t ht e using fun m => h.clopen_surj (a.isLocallyConstant.isClopen_fiber m)
  have cov : (⋃ m, t m) = Set.univ := by
    apply h.clopen_inj (isClopen_iUnion_of_finite ht) isClopen_univ
    rw [Set.preimage_iUnion]
    ext
    simp [e]
  have uniq {m m'} {y} (hy : y ∈ t m) (hy' : y ∈ t m') : m = m' := by
    by_contra ne
    have : t m ∩ t m' = ∅ := by
      apply h.clopen_inj ((ht m).inter (ht m')) isClopen_empty
      rw [Set.preimage_inter, e, e]
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨h1, h2⟩
      exact ne ((show a x = m from h1).symm.trans h2)
    exact (Set.ext_iff.mp this y).mp ⟨hy, hy'⟩
  choose b hb using fun y => Set.mem_iUnion.mp (show y ∈ ⋃ m, t m by rw [cov]; trivial)
  refine ⟨⟨b, ?_⟩, fun x => uniq (hb (f x)) ((Set.ext_iff.mp (e (a x)) x).mpr rfl)⟩
  intro s
  refine isOpen_iff_forall_mem_open.mpr fun y hy =>
    ⟨t (b y), ?_, (ht _).isOpen, hb y⟩
  intro z hz
  change b z ∈ s
  exact uniq hz (hb z) ▸ hy

end IntegralLLP

end OAI.NumberTheory.Transcendence
