module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Sum
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Big
public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Thick
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Refinement of denominators

For computing maps from cells after localization.

`Refines D G T`, with classes of cells `G` (finite relations)
and `D` (test objects), and a triangulated subcategory `T` of the
presheaf homotopy category:

* G is killed by T.
* A map from A (in the thick hull of D) into a T-object is zero after
  G-weak cell refinement.

Thus **any denominator into A can be refined to a G-weak cell map**.

Also consider `Mini G`, the Verdier quotient killing only G.
This satisfies refinement. We study the kernel `negligible D G` of
maps from test cells in this quotient. To obtain refinement for a
larger T, it suffices to put T in that kernel.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OAI.NumberTheory.Transcendence.DA

open Cell

variable {k : Type} [Field k]
local notation "S" => Cell (SmFT k)
local notation "F" => cellY (SmFT k)

structure Refines (D G : S → Prop) (T : ObjectProperty (HoP k)) : Prop where
  sub {A} : Thick G A → T ((F).obj A)
  kill {A : S} : Thick D A → ∀ {X}, T X → ∀ (f : (F).obj A ⟶ X),
    ∃ (B : S) (s : B ⟶ A), weak G s ∧ (F).map s ≫ f = 0

variable {D G : Cell (SmFT k) → Prop} {A B : Cell (SmFT k)} {X : HoP k}

namespace Refines

variable {T : ObjectProperty (HoP k)} (r : Refines D G T)
include r

lemma denom (a : Thick D A) {s : X ⟶ (F).obj A} (hs : T.trW s) :
    ∃ (B : S) (t : B ⟶ A) (i : (F).obj B ⟶ X), weak G t ∧ i ≫ s = (F).map t := by
  obtain ⟨_, f, _, d, h⟩ := (T.trW_iff _).mp hs
  obtain ⟨_,t,b,e⟩ := r.kill a h f
  obtain ⟨i,w⟩ := Triangle.coyoneda_exact₂ _ d ((F).map t) e
  exact ⟨_,t,i,b,w.symm⟩

lemma trW {f : A ⟶ B} (hf : weak G f) : T.trW ((F).map f) :=
  ObjectProperty.trW.mk _ (cellY_triangle f) (r.sub hf)

lemma iso {f : A ⟶ B} (hf : weak G f) : IsIso (T.trW.Q.map ((F).map f)) :=
  Localization.inverts _ _ _ (r.trW hf)

variable [T.IsTriangulated]

lemma roof (a : Thick D A) (f : T.trW.Q.obj ((F).obj A) ⟶ T.trW.Q.obj X) :
    ∃ (B : S) (t : B ⟶ A) (g : (F).obj B ⟶ X), weak G t ∧
      T.trW.Q.map ((F).map t) ≫ f = T.trW.Q.map g := by
  obtain ⟨_,s,g,hs,h⟩ := Verdier.roof _ T.trW f
  obtain ⟨_,t,i,ht,e⟩ := r.denom a hs
  exact ⟨_,t,i ≫ g,ht,by rw [← e, Functor.map_comp, Category.assoc, h, Functor.map_comp]⟩

lemma eq_iff (a : Thick D A) (f g : (F).obj A ⟶ X) :
    T.trW.Q.map f = T.trW.Q.map g ↔
      ∃ (B : S) (t : B ⟶ A), weak G t ∧ (F).map t ≫ f = (F).map t ≫ g := by
  rw [T.trW.map_eq_iff_precomp T.trW.Q f g]
  constructor
  · rintro ⟨_,s,hs,h⟩
    obtain ⟨_,t,i,ht,e⟩ := r.denom a hs
    exact ⟨_,t,ht,by rw [← e, Category.assoc, h, Category.assoc]⟩
  · rintro ⟨_,t,ht,h⟩
    exact ⟨_,_,r.trW ht,h⟩

lemma bijective (a : Thick D A)
    (h : ∀ {B C : S} (s : C ⟶ B), weak G s →
      Function.Bijective (fun g : (F).obj B ⟶ X => (F).map s ≫ g)) :
    Function.Bijective (T.trW.Q.map : ((F).obj A ⟶ X) → _) := by
  constructor
  · intro f g e
    obtain ⟨_,t,ht,w⟩ := (r.eq_iff a _ _).mp e
    exact (h t ht).1 w
  · intro f
    obtain ⟨_,t,g,ht,w⟩ := r.roof a f
    obtain ⟨u, rfl⟩ := (h t ht).2 g
    have := r.iso ht
    exact ⟨u,by rw [← cancel_epi (T.trW.Q.map ((F).map t)), w, Functor.map_comp]⟩

end Refines

abbrev smallNull (G : S → Prop) : ObjectProperty (HoP k) :=
  (hthick G).map (hcellY (SmFT k))

abbrev Mini (G : S → Prop) :=
  (smallNull G).trW.Localization

abbrev R (G : S → Prop) : HoP k ⥤ Mini G :=
  (smallNull G).trW.Q

abbrev V (G : S → Prop) : S ⥤ Mini G :=
  F ⋙ R G

lemma exactCell_V (G : S → Prop) : ExactCell (V G) :=
  exactCell_cellY.comp _

lemma mini_refines (D G : S → Prop) : Refines D G (smallNull G) where
  sub {A} a := ⟨(hproj _).obj A,a,⟨Iso.refl _⟩⟩
  kill {A} _ {X} h f := by
    obtain ⟨Z,z,⟨i⟩⟩ := h
    obtain ⟨g,e⟩ := (hcellY (SmFT k)).map_surjective
      (X := (hproj _).obj A) (Y := Z) (f ≫ i.inv)
    obtain ⟨B,s,_,d⟩ := distinguished_cocone_triangle₁ g
    obtain ⟨_,rfl⟩ := hproj_surjective _ B
    obtain ⟨t,rfl⟩ := (hproj _).map_surjective s
    refine ⟨_,t,(weak_iff _ _).mpr (ObjectProperty.trW.mk _ d z),?_⟩
    rw [← cancel_mono i.inv, zero_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) e.symm).trans
      (comp_distTriang_mor_zero₁₂ _ ((hcellY (SmFT k)).map_distinguished _ d))

lemma iso_V {f : A ⟶ B} (hf : weak G f) : IsIso ((V G).map f) :=
  (mini_refines G G).iso hf

open scoped ZeroObject in
lemma zero_R (hx : smallNull G X) : IsZero ((R G).obj X) :=
  have h : (smallNull G).trW (0 : 0 ⟶ X) := ObjectProperty.trW.mk _ (contractible_distinguished₁ X) hx
  have := Localization.inverts (R G) _ _ h
  ((R G).map_isZero (isZero_zero _)).of_iso (asIso ((R G).map (0 : 0 ⟶ X))).symm

lemma zero_V (a : Thick G A) : IsZero ((V G).obj A) :=
  zero_R ((mini_refines G G).sub a)

/-- Fraction representation at arbitrary source cell in the small quotient. -/
lemma mini_roof (f : (V G).obj A ⟶ (R G).obj X) :
    ∃ (B : S) (t : B ⟶ A) (g : (F).obj B ⟶ X), weak G t ∧
      (V G).map t ≫ f = (R G).map g :=
  (mini_refines (fun _ => True) G).roof (Thick.of (A := A) trivial) f

/-- The test objects imaged in `Mini`. -/
def probeObjects (D G : S → Prop) : ObjectProperty (Mini G) :=
  ObjectProperty.map (Thick D) (V G)

instance : (probeObjects D G).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    rintro _ ⟨A,a,⟨e⟩⟩
    exact ⟨_,Thick.shift n a,
      ⟨((V G).commShiftIso n).app A ≪≫ (shiftFunctor _ n).mapIso e⟩⟩⟩

/-- Orthogonal to the test objects modulo small-quotient relations. -/
def negligible (D G : S → Prop) : ObjectProperty (HoP k) :=
  (probeObjects D G).rightOrthogonal.inverseImage (R G)

instance : (negligible D G).IsTriangulated :=
  ObjectProperty.instIsTriangulatedInverseImage (probeObjects D G).rightOrthogonal (R G)

instance : (negligible D G).IsStableUnderRetracts :=
  ⟨fun r h _ f a => by
    have := h (f ≫ (R G).map r.i) a
    simpa [← Functor.map_comp] using congrArg (· ≫ (R G).map r.r) this⟩

lemma negligible_iff :
    negligible D G X ↔
      ∀ (A : S), Thick D A → ∀ f : (V G).obj A ⟶ (R G).obj X, f = 0 := by
  refine ⟨fun h _ a f => h f ⟨_,a,⟨Iso.refl _⟩⟩, ?_⟩
  rintro h _ f ⟨A,a,⟨e⟩⟩
  rw [← cancel_epi e.hom, comp_zero]
  exact h A a _

lemma negligible_small (h : smallNull G X) : negligible D G X :=
  negligible_iff.mpr (fun _ _ _ => (zero_R h).eq_of_tgt ..)

/-- If maps into X and its shifts vanish out of generator cells,
X is negligible. -/
lemma negligible_of_generators
    (h : ∀ (A : S), D A → ∀ (n : ℤ)
      (f : (V G).obj A ⟶ (R G).obj (X⟦n⟧)), f = 0) :
    negligible D G X := by
  let P : ObjectProperty (Mini G) := fun Y => Y = (R G).obj X
  let N := (P.shiftClosure ℤ).leftOrthogonal
  have : N.IsStableUnderRetracts := ⟨fun r p _ f a => by
    simpa [← Category.assoc] using congrArg (r.i ≫ ·) (p (r.r ≫ f) a)⟩
  refine negligible_iff.mpr (fun A a =>
    fun f => (exactCell_V G).thick N ?_ a f (P.le_shiftClosure _ rfl))
  rintro B b _ g ⟨_,n,e,rfl⟩
  let t := e ≪≫ ((R G).commShiftIso n).symm.app X
  rw [← cancel_mono t.hom, zero_comp]
  exact h B b n _

lemma negligible_kill (h : negligible D G X) (a : Thick D A)
    (f : (F).obj A ⟶ X) :
    ∃ (B : S) (s : B ⟶ A), weak G s ∧ (F).map s ≫ f = 0 := by
  have e : (R G).map f = (R G).map 0 :=
    (negligible_iff.mp h A a ((R G).map f)).trans ((R G).map_zero ((F).obj A) X).symm
  obtain ⟨_,s,hs,w⟩ := ((mini_refines D G).eq_iff a f 0).mp e
  exact ⟨_,s,hs,w.trans comp_zero⟩

lemma refines_of_le_negligible (T : ObjectProperty (HoP k))
    [T.IsTriangulated] [T.IsStableUnderRetracts]
    (h : ∀ A, G A → T ((F).obj A))
    (le : T ≤ negligible D G) :
    Refines D G T where
  sub := exactCell_cellY.thick T h
  kill a _ t := negligible_kill (le _ t) a

def Supported (D G : S → Prop) : Prop :=
  ∀ A, G A → Thick D A

lemma Supported.thick (s : Supported D G) (h : Thick G A) : Thick D A :=
  ((hthick_le_iff (hthick D)).mpr s) ((hproj _).obj A) h

lemma Supported.source (s : Supported D G) (a : Thick D A) {t : B ⟶ A} (w : weak G t) :
    Thick D B :=
  (Thick.cone_iff_of_target t a).mp (s.thick w)

lemma negligible_of_raw (s : Supported D G)
    (h : ∀ A, Thick D A → ∀ f : (F).obj A ⟶ X, (R G).map f = 0) :
    negligible D G X := by
  refine negligible_iff.mpr ?_
  intro A a f
  obtain ⟨_,t,g,w,e⟩ := mini_roof f
  have := iso_V w
  rw [← cancel_epi ((V G).map t), comp_zero, e]
  exact h _ (s.source a w) g

lemma negligible_mono {G' : S → Prop}
    (s : Supported D G') (le : Supported G' G) :
    negligible D G ≤ negligible D G' := by
  intro X h
  refine negligible_of_raw s ?_
  intro A a f
  obtain ⟨_,t,w,e⟩ := negligible_kill h a f
  have := (mini_refines D G').iso (f := t) (le.thick w)
  rw [← cancel_epi ((R G').map ((F).map t)), comp_zero, ← Functor.map_comp, e,
    Functor.map_zero]

section Compact

open Cx

variable {ι : Type}

lemma cell_compact_raw (Y : ι → PSh k) (f : A.yoneda ⟶ sumF Y) :
    ∃ (t : Finset ι) (g : ∀ i, A.yoneda ⟶ Y i), ∀ s, t ⊆ s →
      ∑ i ∈ s, g i ≫ sumF.ι Y i = f := by
  classical
  choose support hs using fun j : A.ι => sum.finite ((f.app _).f (-A.deg j) (A.gen j _))
  refine ⟨Finset.univ.biUnion support, fun i => f ≫ sumF.π Y i, fun s h => yoneda_hom_ext ?_⟩
  intro j n e
  obtain rfl : n = -A.deg j := by omega
  simp
  exact sum.sum_ι_π s _ (fun i u => hs j i (fun m =>
    u (h (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,m⟩))))

/-- Raw presheaf compactness in the homotopy category. -/
lemma cell_compact_sum (Y : ι → PSh k) (f : (F).obj A ⟶ (K k).obj (sumF Y)) :
    ∃ (t : Finset ι) (g : ∀ i, (F).obj A ⟶ (K k).obj (Y i)), ∀ s, t ⊆ s →
      ∑ i ∈ s, g i ≫ (K k).map (sumF.ι Y i) = f := by
  change (K k).obj A.yoneda ⟶ _ at f
  obtain ⟨f,rfl⟩ := (K k).map_surjective f
  obtain ⟨t,g,h⟩ := cell_compact_raw Y f
  refine ⟨t,fun i => (K k).map (g i), fun s w => ?_⟩
  have e := congrArg (K k).map (h s w)
  simpa only [Functor.map_sum, Functor.map_comp] using! e

def K_isColimit (Y : ι → PSh k) :
    IsColimit (Cofan.mk _ (fun i => (K k).map (sumF.ι Y i))) :=
  isColimitCofanMkObjOfIsColimit (K k) Y _ (sumF.isColimit Y)

lemma cell_compact {Z : ι → HoP k} {c : Cofan Z} (hc : IsColimit c) (f : (F).obj A ⟶ c.pt) :
    ∃ (t : Finset ι) (g : ∀ i, (F).obj A ⟶ Z i), ∀ s, t ⊆ s →
      ∑ i ∈ s, g i ≫ c.inj i = f := by
  let Y := fun i => (K k).objPreimage (Z i)
  let e (i) : (K k).obj (Y i) ≅ Z i := (K k).objObjPreimageIso (Z i)
  let j := fun i => (K k).map (sumF.ι Y i)
  let a := Cofan.IsColimit.desc hc (fun i => (e i).inv ≫ j i)
  let b : (K k).obj (sumF Y) ⟶ c.pt :=
    Cofan.IsColimit.desc (K_isColimit Y) (fun i => (e i).hom ≫ c.inj i)
  have aj (i) : c.inj i ≫ a = (e i).inv ≫ j i := Cofan.IsColimit.fac hc _ i
  have jb (i) : j i ≫ b = (e i).hom ≫ c.inj i :=
    Cofan.IsColimit.fac (K_isColimit Y) (fun i => (e i).hom ≫ c.inj i) i
  have ab : a ≫ b = 𝟙 _ := by
    apply Cofan.IsColimit.hom_ext hc
    intro i
    rw [← Category.assoc, aj, Category.assoc, jb, Iso.inv_hom_id_assoc, Category.comp_id]
  obtain ⟨t,g,h⟩ := cell_compact_sum Y (f ≫ a)
  refine ⟨t,fun i => g i ≫ (e i).hom, fun s w => ?_⟩
  have h' : ∑ i ∈ s, g i ≫ j i = f ≫ a := h s w
  simpa only [Preadditive.sum_comp, Category.assoc, jb, ab, Category.comp_id] using
    congrArg (· ≫ b) h'

lemma negligible_localizing (s : Supported D G) :
    Verdier.Localizing (negligible D G) where
  coproduct {ι} {Z} c hc h := by
    refine negligible_of_raw s (fun A a f => ?_)
    obtain ⟨t,g,e⟩ := cell_compact hc f
    rw [← e t (Finset.Subset.refl _), Functor.map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have z : (R G).map (g i) = 0 :=
      negligible_iff.mp (h i) A a ((R G).map (g i))
    rw [Functor.map_comp, z, zero_comp]

lemma Refines.compact {T : ObjectProperty (HoP k)} [T.IsTriangulated]
    (r : Refines D G T) (a : Thick D A)
    {Z : ι → HoP k} {c : Cofan Z} (hc : IsColimit c)
    (f : T.trW.Q.obj ((F).obj A) ⟶ T.trW.Q.obj c.pt) :
    ∃ (t : Finset ι) (g : ∀ i, T.trW.Q.obj ((F).obj A) ⟶ T.trW.Q.obj (Z i)),
      ∀ s, t ⊆ s → ∑ i ∈ s, g i ≫ T.trW.Q.map (c.inj i) = f := by
  obtain ⟨_,u,g,w,e⟩ := r.roof a f
  obtain ⟨t,h,hg⟩ := cell_compact hc g
  have := r.iso w
  refine ⟨t,fun i => inv (T.trW.Q.map ((F).map u)) ≫ T.trW.Q.map (h i), fun s q => ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum, ← Functor.map_comp,
    ← Functor.map_sum]
  rw [hg s q, ← e, IsIso.inv_hom_id_assoc]

end Compact

end OAI.NumberTheory.Transcendence.DA
