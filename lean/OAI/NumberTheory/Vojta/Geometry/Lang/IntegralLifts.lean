module

public import OAI.NumberTheory.Vojta.Geometry.Lang.AdmissibleSets
public import OAI.NumberTheory.Vojta.Geometry.Lang.SpreadingMorphisms
import Mathlib.AlgebraicGeometry.SpreadingOut

/-!
# Lifting integral points

An `Admissible` set of points in the integral case can be spread
over a **single** generic open of the base, avoiding the boundary
there. This will be applied with the base

* a spectrum of a ring of S-integers in a number field; or
* a curve in the induction step.

For the latter application, we retain the original family and its
sections to control integrality after specializing.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Lang

variable {K : Type} [Field K] {S : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian S]
  {η : Sp K ⟶ S}

private lemma spreadFamily (hη : IsGenericInclusion η)
    {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] (a : Sp K ⟶ Sp A)
    {M F : Scheme.{0}} (m : M ⟶ Sp A) [LocallyOfFiniteType m] [QuasiCompact m]
    {i : F ⟶ M} {p : F ⟶ Sp K} (sq : IsPullback i p m a)
    {Y : Scheme.{0}} (q : Y ⟶ S) [LocallyOfFiniteType q]
    (v : F ⟶ Y) (hv : v ≫ q = p ≫ η) :
    ∃ (U : S.Opens) (e : Sp K ⟶ U.toScheme) (u : U.toScheme ⟶ Sp A),
      e ≫ U.ι = η ∧ e ≫ u = a ∧
      ∃ (R : Scheme.{0}) (l : R ⟶ M) (r : R ⟶ U.toScheme) (g : R ⟶ Y) (b : F ⟶ R),
        IsPullback l r m u ∧ g ≫ q = r ≫ U.ι ∧
        b ≫ l = i ∧ b ≫ r = p ≫ e ∧ b ≫ g = v := by
  obtain ⟨U₀, h₀, u₀, e₀, he₀, he₀u⟩ :
      ∃ (U₀ : S.Opens) (_ : genericPoint S ∈ U₀)
       (u₀ : U₀.toScheme ⟶ Sp A) (e₀ : Sp K ⟶ U₀.toScheme),
        e₀ ≫ U₀.ι = η ∧ e₀ ≫ u₀ = a := by
    obtain ⟨j, hj⟩ := hη
    have : LocallyOfFiniteType (Sp.map (algebraMap ℤ A)) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    obtain ⟨U₀, h₀, u₀, hw, _⟩ := spread_out_of_isGermInjective'
      (specZIsTerminal.from S) (Sp.map (algebraMap ℤ A))
      (x := genericPoint S) (j.inv ≫ a) (specZIsTerminal.hom_ext _ _)
    refine ⟨U₀, h₀, u₀, j.hom ≫ U₀.fromSpecStalkOfMem _ h₀, ?_, ?_⟩
    · rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
      exact hj
    · rw [Category.assoc, ← hw, j.hom_inv_id_assoc]
  let l := pullback.fst m u₀
  let r := pullback.snd m u₀
  let x := r ≫ U₀.ι
  have : LocallyOfFinitePresentation q :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  have : LocallyOfFiniteType x := inferInstanceAs (LocallyOfFiniteType (r ≫ U₀.ι))
  have : QuasiCompact x := inferInstanceAs (QuasiCompact (r ≫ U₀.ι))
  have pb : IsPullback l r m u₀ := .of_hasPullback ..
  let f := pb.lift i (p ≫ e₀) (by rw [sq.w, Category.assoc, he₀u])
  have fl : f ≫ l = i := pb.lift_fst ..
  have sqf : IsPullback f p x η := by
    have top : IsPullback f p r e₀ := .of_right (by rwa [fl, he₀u]) (pb.lift_snd ..) pb
    have bot : IsPullback e₀ (𝟙 _) U₀.ι η := .of_vert_isIso_mono ⟨by simp [he₀]⟩
    simpa only [Category.comp_id] using top.paste_vert bot
  obtain ⟨U, hU, gU, b, g, hb, hbg, hg⟩ :=
    spreadHom hη sqf q x v (hv.trans sqf.w.symm) h₀
  let k := S.homOfLE hU
  have hk : k ≫ U₀.ι = U.ι := S.homOfLE_ι _
  have range : Set.range η ⊆ Set.range U.ι := by
    rw [hη.range_eq, Scheme.Opens.range_ι, Set.singleton_subset_iff]
    exact gU
  let e := IsOpenImmersion.lift U.ι η range
  have he : e ≫ U.ι = η := IsOpenImmersion.lift_fac ..
  have hek : e ≫ k = e₀ := by rw [← cancel_mono U₀.ι, Category.assoc, hk, he, he₀]
  have res := (isPullback_morphismRestrict x U).flip
  have res' : IsPullback (x ⁻¹ᵁ U).ι (x ∣_ U) r k := by
    have bot : IsPullback k (𝟙 _) U₀.ι U.ι := .of_vert_isIso_mono ⟨by simp [hk]⟩
    refine .of_bot (by rw [Category.comp_id]; exact res) ?_ bot
    rw [← cancel_mono U₀.ι, Category.assoc, Category.assoc, hk]
    exact res.w
  refine ⟨U, e, k ≫ u₀, he, by rw [← Category.assoc, hek, he₀u],
    _, _, _, g, b, res'.paste_horiz pb, hg.trans res.w,
    by rw [← Category.assoc, hb, fl], ?_, hbg⟩
  rw [← cancel_mono U.ι, Category.assoc, Category.assoc, he, ← res.w,
    ← Category.assoc, hb, sqf.w]

variable {X : Scheme.{0}} {p : X ⟶ Sp K} {D : Set X} {P : Set (Sp K ⟶ X)}

/-- Spread the family over U. R is the base change of M to U.
For each point under consideration, we have a U-section t of R
giving that point (in Y) generically; moreover t comes from a
section s of M. -/
public lemma Admissible.spread (hP : Admissible p D P) (hd : D ≠ ∅)
    (hη : IsGenericInclusion η)
    {Y : Scheme.{0}} (q : Y ⟶ S) [LocallyOfFiniteType q]
    (j : X ⟶ Y) (w : j ≫ q = p ≫ η)
    {B : Set Y} (hB : IsClosed B) (hb : j ⁻¹' B ⊆ D) :
    ∃ (U : S.Opens) (e : Sp K ⟶ U.toScheme), e ≫ U.ι = η ∧
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra.FiniteType ℤ A)
        (u : U.toScheme ⟶ Sp A) (M : Scheme.{0}) (m : M ⟶ Sp A)
        (_ : LocallyOfFiniteType m) (_ : QuasiCompact m)
        (R : Scheme.{0}) (l : R ⟶ M) (r : R ⟶ U.toScheme) (g : R ⟶ Y),
        IsPullback l r m u ∧ g ≫ q = r ≫ U.ι ∧
        (∀ z, g z ∉ B) ∧
        ∀ x ∈ P, ∃ (s : Sp A ⟶ M) (t : U.toScheme ⟶ R),
          s ≫ m = 𝟙 _ ∧ t ≫ l = u ≫ s ∧ t ≫ r = 𝟙 _ ∧ e ≫ t ≫ g = x ≫ j := by
  obtain ⟨A, _, _, _, _, M, m, _, _, F, i, v, sq, avoid, lift⟩ :=
    hP.integral.resolve_left hd
  let W : Y.Opens := ⟨Bᶜ, hB.isOpen_compl⟩
  have range : Set.range (v ≫ j) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩ bz
    exact avoid z (hb bz)
  let f := IsOpenImmersion.lift W.ι (v ≫ j) range
  have fι : f ≫ W.ι = v ≫ j := IsOpenImmersion.lift_fac ..
  obtain ⟨U, e, u, he, eu, R, l, r, g, b, pb, hg, bl, br, bg⟩ :=
    spreadFamily hη _ m sq (W.ι ≫ q) f (by
      rw [← Category.assoc, fι, Category.assoc, Category.assoc, w])
  refine ⟨U, e, he, A, ‹_›, ‹_›, u, M, m, ‹_›, ‹_›, R, l, r, g ≫ W.ι,
    pb, by rw [Category.assoc, hg], fun z => (g z).property, ?_⟩
  intro x hx
  obtain ⟨s, y, sm, yi, yv⟩ := lift x hx
  let t := pb.lift (u ≫ s) (𝟙 _) (by rw [Category.assoc, sm, Category.comp_id, Category.id_comp])
  have tl : t ≫ l = u ≫ s := pb.lift_fst ..
  have tr : t ≫ r = 𝟙 _ := pb.lift_snd ..
  refine ⟨s, t, sm, tl, tr, ?_⟩
  have et : e ≫ t = y ≫ b := by
    apply pb.hom_ext
    · rw [Category.assoc, tl, ← Category.assoc, eu, Category.assoc y, bl, yi]
    · rw [Category.assoc, tr, Category.comp_id, Category.assoc y, br,
        ← Category.assoc, ← Category.assoc y, yv, hP.rational x hx, Category.id_comp]
  rw [← Category.assoc, et, Category.assoc, ← Category.assoc b, bg, fι, ← Category.assoc, yv]

public lemma Admissible.exists_lifts (hP : Admissible p D P) (hd : D ≠ ∅)
    (hη : IsGenericInclusion η)
    {Y : Scheme.{0}} (q : Y ⟶ S) [LocallyOfFiniteType q]
    (j : X ⟶ Y) (w : j ≫ q = p ≫ η)
    {B : Set Y} (hB : IsClosed B) (hb : j ⁻¹' B ⊆ D) :
    ∃ (U : S.Opens) (i : Sp K ⟶ U.toScheme),
      i ≫ U.ι = η ∧ ∀ x ∈ P, ∃ s : U.toScheme ⟶ Y,
        s ≫ q = U.ι ∧ i ≫ s = x ≫ j ∧ ∀ u, s u ∉ B := by
  obtain ⟨U, i, hi, _, _, _, _, _, _, _, _, _, _, _, g, _, hg, avoid, lift⟩ :=
    hP.spread hd hη q j w hB hb
  refine ⟨U, i, hi, ?_⟩
  intro x hx
  obtain ⟨_, t, _, _, tr, h⟩ := lift x hx
  exact ⟨t ≫ g, by rw [Category.assoc, hg, ← Category.assoc, tr, Category.id_comp],
    h, fun u => avoid (t u)⟩

end OAI.NumberTheory.Vojta.Geometry.Lang
