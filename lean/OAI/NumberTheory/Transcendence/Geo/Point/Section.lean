module

public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Rational points / sections

`X.ratPt` on `SchFT R` uses `Sp.pt (RingHom.id R)`.
`sectionEquiv` identifies these with sections.
`Cart.ratEquiv` identifies rational points of a base change
with the fiber of points over `Sp.pt f`.

For algebraically closed fields we translate the closed point
bijection to this `SFT` language, with consequences like detecting
factorization into a closed subscheme on rational points.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

namespace SFT

section

variable {R A : Type u} [CommRing R] [CommRing A]
variable {X Y : SchFT R}

/-- R-valued points over R. -/
abbrev ratPt (X : SchFT R) := X.pt (Sp.pt (.id R))

/-- Rational points as sections. -/
def sectionEquiv (X : SchFT R) : X.ratPt ≃ (base (Sp R) ⟶ X) where
  toFun x := ⟨x.val.hom, (congrArg Scheme.pt.hom x.property).trans Sp.map_id⟩
  invFun s := ⟨⟨s.hom⟩, Scheme.pt.ext (s.over.trans Sp.map_id.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma sectionEquiv_hom (x : X.ratPt) :
    (X.sectionEquiv x).hom = x.val.hom := rfl

@[simp] lemma sectionEquiv_pt (f : X ⟶ Y) (x : X.ratPt) :
    Y.sectionEquiv (f.pt x) = X.sectionEquiv x ≫ f := rfl

@[simp] lemma pt_sectionEquiv (x : X.ratPt) (b : (base (Sp R)).ratPt) :
    (X.sectionEquiv x).pt b = x := by
  apply X.sectionEquiv.injective
  rw [sectionEquiv_pt, Subsingleton.elim ((base _).sectionEquiv b) (𝟙 _), Category.id_comp]

lemma sectionEquiv_symm (s : base (Sp R) ⟶ X) :
    X.sectionEquiv.symm s = s.pt (basePt _) := by
  obtain ⟨x,rfl⟩ := X.sectionEquiv.surjective s
  rw [Equiv.symm_apply_apply, pt_sectionEquiv]

/-- Evaluate a section over a given R-algebra. -/
lemma section_eval_val (x : X.ratPt) (f : R →+* A) :
    ((X.sectionEquiv x).pt (basePt (Sp.pt f))).val = x.val.map f := rfl

namespace Cart

variable {f : R →+* A} {X' Y' : SchFT A}

/-- Rational points of the base change. -/
def ratEquiv (a : Cart (Sp.map f) X' X) : X'.ratPt ≃ X.pt (Sp.pt f) :=
  a.ptEquiv' (by rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp])

lemma ratEquiv_val (a : Cart (Sp.map f) X' X) (x : X'.ratPt) :
    (a.ratEquiv x).val = a.hom.pt x.val := rfl

lemma Comm.rat_pt {a : Cart (Sp.map f) X' X} {b : Cart (Sp.map f) Y' Y}
    {g' : X' ⟶ Y'} {g : X ⟶ Y} (h : a.Comm b g' g) (x : X'.ratPt) :
    b.ratEquiv (g'.pt x) = g.pt (a.ratEquiv x) :=
  Subtype.ext (h.pb.pt_comm x.val).symm

end Cart

end

variable {k : Type u} [Field k] {X Y : SchFT k}

lemma support_injective (X : SchFT k) :
    Function.Injective fun x : X.ratPt => x.val.support :=
  fun _x _y h => Subtype.ext (Scheme.pt.rational_ext X.π _x.property _y.property h)

lemma ratPt_closed (x : X.ratPt) : IsClosed {x.val.support} := by
  have : IsClosedImmersion x.val.hom :=
    isClosedImmersion_of_comp_eq_id X.π _ (X.sectionEquiv x).over
  have e : Set.range x.val.hom = {x.val.support} :=
    Set.range_eq_singleton fun p => congrArg x.val.hom (Subsingleton.elim p _)
  rw [← e]
  exact x.val.hom.isClosedEmbedding.isClosed_range

variable [IsAlgClosed k]

lemma exists_ratPt {x : X.X} (h : IsClosed {x}) :
    ∃ y : X.ratPt, y.val.support = x :=
  ⟨X.sectionEquiv.symm ⟨pointOfClosedPoint X.π x h, pointOfClosedPoint_comp ..⟩,
    pointOfClosedPoint_apply ..⟩

/-- Nullstellensatz. -/
def ratPtEquivClosed (X : SchFT k) : X.ratPt ≃ closedPoints X.X :=
  Equiv.ofBijective (fun x => ⟨x.val.support, ratPt_closed x⟩) ⟨
    fun _ _ h => X.support_injective (congrArg Subtype.val h),
    fun x => by obtain ⟨y, hy⟩ := exists_ratPt x.property; exact ⟨y, Subtype.ext hy⟩⟩

lemma ratPtEquivClosed_val (x : X.ratPt) :
    (X.ratPtEquivClosed x).val = x.val.support := rfl

lemma exists_ratPt_mem {Z : Set X.X} (h : Z.Nonempty) (hc : IsLocallyClosed Z) :
    ∃ x : X.ratPt, x.val.support ∈ Z := by
  have := LocallyOfFiniteType.jacobsonSpace X.π
  obtain ⟨x,hx,hxc⟩ := nonempty_inter_closedPoints h hc
  obtain ⟨x,rfl⟩ := exists_ratPt hxc
  exact ⟨x,hx⟩

lemma denseRange_ratPt (X : SchFT k) :
    DenseRange fun x : X.ratPt => x.val.support := by
  have := LocallyOfFiniteType.jacobsonSpace X.π
  exact (dense_iff_closure_eq.mpr (closure_closedPoints (X := X.X))).mono
    fun _ hx => exists_ratPt hx

lemma Hom.ext_ratPt [IsReduced X.X] (f g : X ⟶ Y)
    (h : ∀ x : X.ratPt, f.pt x = g.pt x) : f = g :=
  Hom.ext (ext_of_apply_eq Y.π Set.univ isOpen_univ.isLocallyClosed dense_univ
    (by
      intro x _ hx
      obtain ⟨x,rfl⟩ := exists_ratPt hx
      exact congrArg (fun y => y.val.support) (h x))
    (f.over.trans g.over.symm))

lemma Hom.ratPt_mem_range (f : X ⟶ Y) (y : Y.ratPt) :
    y ∈ Set.range f.pt ↔ y.val.support ∈ Set.range f.hom := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.support, rfl⟩
  · rintro ⟨x,hx⟩
    obtain ⟨x,hx⟩ := exists_ratPt_mem ⟨x,hx⟩
      ((ratPt_closed y).preimage f.hom.continuous).isLocallyClosed
    exact ⟨x, Y.support_injective hx⟩

end SFT

open CategoryTheory.Limits

lemma IsClosedImmersion.exists_lift_of_reduced {X Y Z : Scheme.{u}}
    [IsReduced X] (f : X ⟶ Z) (i : Y ⟶ Z) [IsClosedImmersion i]
    (h : Set.range f ⊆ Set.range i) :
    ∃ g : X ⟶ Y, g ≫ i = f := by
  have : Surjective (pullback.fst f i) :=
    ⟨fun x => by
      rw [← Set.mem_range, Scheme.Pullback.range_fst]
      exact h (Set.mem_range_self x)⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst f i)
  exact ⟨inv (pullback.fst f i) ≫ pullback.snd f i, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

namespace SFT

lemma exists_lift_of_reduced {S : Scheme.{u}} {X Y Z : SFT S}
    [IsReduced X.X] (f : X ⟶ Z) (i : Y ⟶ Z) [IsClosedImmersion i.hom]
    (h : Set.range f.hom ⊆ Set.range i.hom) :
    ∃ g : X ⟶ Y, g ≫ i = f := by
  obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced f.hom i.hom h
  exact ⟨⟨g, by rw [← i.over, ← Category.assoc, hg, f.over]⟩, Hom.ext hg⟩

lemma exists_lift_of_ratPt {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : SchFT k}
    [IsReduced X.X] (f : X ⟶ Z) (i : Y ⟶ Z) [IsClosedImmersion i.hom]
    (h : ∀ x : X.ratPt, f.pt x ∈ Set.range i.pt) :
    ∃ g : X ⟶ Y, g ≫ i = f := by
  apply exists_lift_of_reduced
  rintro _ ⟨x,rfl⟩
  refine X.denseRange_ratPt.induction_on x
    (i.hom.isClosedEmbedding.isClosed_range.preimage f.hom.continuous)
    (fun y => (i.ratPt_mem_range _).mp (h y))

end SFT

end AlgebraicGeometry
