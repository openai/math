module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.CategoryTheory.Skeletal
import Mathlib.Data.Finsupp.Encodable
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Countability of finite-type separated schemes over countable noetherian rings

Via effective epimorphisms from affine schemes and presentation of finite type rings.
A sketch is an affine of finite type with a specified presentation. Every scheme
in question admits a faithfully flat cover by a single sketch. There are only
countably many sketches and morphisms of them.

For an arrow X → Y and fixed charts A → X and B → Y, there is a further sketch
C such that the composite A → Y can be lifted to B on a cover C → A. This
determines the arrow, proving countability.

Finally we give each scheme by a story, a presentation as the coequalizer of a pair
of arrows between sketches. This proves countability up to iso.

Used for Nori gauge compactness results.
-/

noncomputable section
namespace AlgebraicGeometry.SFT.Countability

open CategoryTheory CategoryTheory.Limits

variable {K : Type} [CommRing K]

variable (K) in
private abbrev Sketch := Σ n : ℕ, Ideal (MvPolynomial (Fin n) K)

private abbrev canvas (s : Sketch K) := (MvPolynomial (Fin s.1) K) ⧸ s.2

private def picture (s : Sketch K) : SchFT K where
  X := Sp (canvas s)
  π := Spec.map (CommRingCat.ofHom <| algebraMap K (canvas s))
  sft := {
    toLocallyOfFiniteType := HasRingHomProperty.Spec_iff.mpr <|
      RingHom.finiteType_algebraMap.mpr inferInstance
  }

private lemma repaint {R : CommRingCat} (f : Spec R ⟶ Sp K) [LocallyOfFiniteType f] :
    ∃ (s : Sketch K) (g : (picture s).X ⟶ Spec R), IsIso g ∧ g ≫ f = (picture s).π := by
  let F := Spec.preimage f
  have hF : Spec.map F = f := Spec.map_preimage _
  have : LocallyOfFiniteType (Spec.map F) := hF ▸ inferInstance
  let := F.hom.toAlgebra
  have : Algebra.FiniteType K R := (HasRingHomProperty.Spec_iff (φ := F)
    (P := @LocallyOfFiniteType)).mp inferInstance
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  let s : Sketch K := ⟨n, RingHom.ker p⟩
  let e : canvas s ≃ₐ[K] R := Ideal.quotientKerAlgEquivOfSurjective hp
  let i := e.symm.toRingEquiv.toCommRingCatIso
  refine ⟨s, Spec.map i.hom, inferInstanceAs (IsIso (Spec.map i.hom)), ?_⟩
  show Spec.map _ ≫ _ = Spec.map _
  rw [← hF, ← Spec.map_comp]
  congr 1
  ext x
  exact e.symm.commutes x

set_option backward.isDefEq.respectTransparency.types false in
private lemma hasChart (X : SchFT K) :
    ∃ (s : Sketch K) (p : picture s ⟶ X), Flat p.hom ∧ Surjective p.hom := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  let 𝒰 := X.X.affineCover.finiteSubcover
  let f := (∐ 𝒰.X).isoSpec.inv ≫ Sigma.desc 𝒰.f
  have : Flat (Sigma.desc 𝒰.f) := IsZariskiLocalAtSource.sigmaDesc (fun _ => inferInstance)
  have : LocallyOfFiniteType (Sigma.desc 𝒰.f) :=
    IsZariskiLocalAtSource.sigmaDesc (fun _ => inferInstance)
  obtain ⟨s, g, hg, h⟩ := repaint (f ≫ X.π)
  refine ⟨s, ⟨g ≫ f, (Category.assoc ..).trans h⟩, ?_⟩
  change Flat (g ≫ f) ∧ Surjective (g ≫ f)
  exact ⟨inferInstance, inferInstance⟩

private def corner {A B X : SchFT K} (f : A ⟶ X) (g : B ⟶ X) : SchFT K where
  X := pullback f.hom g.hom
  π := pullback.fst _ _ ≫ A.π

private def fst {A B X : SchFT K} (f : A ⟶ X) (g : B ⟶ X) :
    corner f g ⟶ A := ⟨pullback.fst _ _, rfl⟩

private def snd {A B X : SchFT K} (f : A ⟶ X) (g : B ⟶ X) :
    corner f g ⟶ B := ⟨pullback.snd _ _, by
      change _ = pullback.fst _ _ ≫ _
      rw [← g.over, ← f.over, pullback.condition_assoc]
      rfl⟩

variable [Countable K] [IsNoetherianRing K]

local instance (n : ℕ) : Countable (MvPolynomial (Fin n) K) :=
  AddMonoidAlgebra.coeffEquiv.injective.countable

local instance (n : ℕ) : Countable (Ideal (MvPolynomial (Fin n) K)) := by
  have : Function.Surjective (fun s : Finset (MvPolynomial (Fin n) K) =>
      Ideal.span (s : Set (MvPolynomial (Fin n) K))) :=
    fun I => IsNoetherian.noetherian I
  exact this.countable

local instance (s : Sketch K) : Countable (canvas s) :=
  Ideal.Quotient.mk_surjective.countable

set_option backward.isDefEq.respectTransparency.types false in
local instance (s t : Sketch K) : Countable (picture s ⟶ picture t) := by
  let c (f : picture s ⟶ picture t) := Spec.preimage f.hom
  have hc (f) : CommRingCat.ofHom (algebraMap K (canvas t)) ≫ c f =
      CommRingCat.ofHom (algebraMap K (canvas s)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact f.over
  let r f := (c f).hom.comp (Ideal.Quotient.mk t.2)
  refine Function.Injective.countable
    (f := fun f i => ((r f) (MvPolynomial.X i) : canvas s)) ?_
  intro f g he
  have hr : r f = r g :=
    MvPolynomial.ringHom_ext
      (fun x => ConcreteCategory.congr_hom ((hc f).trans (hc g).symm) x)
      (congrFun he)
  have hm : c f = c g := by
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun hr y
  apply Hom.ext
  simpa only [c, Spec.map_preimage] using! congrArg Spec.map hm

public instance countable_hom (X Y : SchFT K) : Countable (X ⟶ Y) := by
  obtain ⟨s, p, hp, hp'⟩ := hasChart X
  obtain ⟨t, q, hq, hq'⟩ := hasChart Y
  let P (f : picture s ⟶ Y) (c : Σ r, (picture r ⟶ picture s) × (picture r ⟶ picture t)) :=
    Epi c.2.1.hom ∧ c.2.1.hom ≫ f.hom = c.2.2.hom ≫ q.hom
  have sep {f g c} (hf : P f c) (hg : P g c) : f = g := by
    have := hf.1
    exact Hom.ext <| (cancel_epi _).1 (hf.2.trans hg.2.symm)
  have covers (f) : ∃ c, P f c := by
    obtain ⟨r, e, he, he'⟩ := hasChart (corner f q)
    refine ⟨⟨r, e ≫ fst f q, e ≫ snd f q⟩, ?_, ?_⟩
    · have : Flat (fst f q).hom := inferInstanceAs (Flat (pullback.fst ..))
      have : Surjective (fst f q).hom := inferInstanceAs (Surjective (pullback.fst ..))
      show Epi (e.hom ≫ _)
      infer_instance
    · rw [comp_hom, comp_hom, Category.assoc, Category.assoc]
      exact whisker_eq e.hom pullback.condition
  choose code good using covers
  have := Function.Injective.countable (f := code)
    (fun f g h => sep (good f) (by rw [h]; exact good g))
  refine Function.Injective.countable (f := fun f => p ≫ f) ?_
  intro f g h
  exact Hom.ext <| (cancel_epi p.hom).1 (congrArg Hom.hom h)

variable (K) in
private abbrev Story := Σ a b : Sketch K, (picture a ⟶ picture b) × (picture a ⟶ picture b)

private def toldBy (X : SchFT K) (s : Story K) : Prop :=
  ∃ e : picture s.2.1 ⟶ X, ∃ h : s.2.2.1 ≫ e = s.2.2.2 ≫ e,
    Nonempty (IsColimit (Cofork.ofπ e h))

omit [Countable K] [IsNoetherianRing K] in
private theorem exists_story (X : SchFT K) : ∃ s, toldBy X s := by
  obtain ⟨b, p, hp, hp'⟩ := hasChart X
  obtain ⟨a, q, hq, hq'⟩ := hasChart (corner p p)
  have h : fst p p ≫ p = snd p p ≫ p := Hom.ext pullback.condition
  refine ⟨⟨a, b, q ≫ fst p p, q ≫ snd p p⟩, p, ?_, ⟨Cofork.IsColimit.mk' _ (fun c ↦ ?_)⟩⟩
  · rw [Category.assoc, h, Category.assoc]
  have heq : pullback.fst p.hom p.hom ≫ c.π.hom =
      pullback.snd p.hom p.hom ≫ c.π.hom :=
    (cancel_epi q.hom).1 (by
      erw [← Category.assoc, ← Category.assoc]
      exact congrArg Hom.hom c.condition)
  have hd : ∀ {Z : Scheme} (f g : Z ⟶ _), f ≫ p.hom = g ≫ p.hom →
      f ≫ c.π.hom = g ≫ c.π.hom := by
    intro Z f g he
    have ht := whisker_eq (pullback.lift f g he) heq
    erw [pullback.lift_fst_assoc, pullback.lift_snd_assoc] at ht
    exact ht
  change {l : X ⟶ c.pt // p ≫ l = c.π ∧ ∀ {m : X ⟶ c.pt}, p ≫ m = c.π → m = l}
  refine ⟨⟨EffectiveEpi.desc p.hom c.π.hom hd, ?_⟩, Hom.ext (EffectiveEpi.fac _ _ hd), ?_⟩
  · apply (cancel_epi p.hom).1
    erw [← Category.assoc, EffectiveEpi.fac]
    exact c.π.over.trans p.over.symm
  · intro m hm
    exact Hom.ext <| (cancel_epi p.hom).1 <|
      (congrArg Hom.hom hm).trans (EffectiveEpi.fac _ _ hd).symm

public instance countable_skeleton : Countable (Skeleton (SchFT K)) := by
  choose s hs using (fun X => exists_story ((fromSkeleton (SchFT K)).obj X))
  refine Function.Injective.countable (f := s) ?_
  intro X Y h
  rw [← toSkeleton_fromSkeleton_obj X, ← toSkeleton_fromSkeleton_obj Y]
  obtain ⟨pX, eX, ⟨colimX⟩⟩ := hs X
  obtain ⟨pY, eY, ⟨colimY⟩⟩ := show toldBy ((fromSkeleton _).obj Y) (s X) from h ▸ hs Y
  exact congr_toSkeleton_of_iso (colimX.coconePointUniqueUpToIso colimY)

end AlgebraicGeometry.SFT.Countability
