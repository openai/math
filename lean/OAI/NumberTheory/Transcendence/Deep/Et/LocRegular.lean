module

public import OAI.NumberTheory.Transcendence.Deep.Et.LocFlat
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Noetherianity and regularity of strict localization

The key lemma `noetherian_of_approx` is purely commutative algebra: a local
ring with finitely generated maximal ideal admitting faithfully flat Noetherian
models approximating any finite set is Noetherian.
-/

@[expose] public section
open IsLocalRing Ideal
noncomputable section

namespace OAI.NumberTheory.Transcendence

section CommAlg
variable {R : Type*} [CommRing R]

private lemma max_not_fg (I : Ideal R) (h : ¬ I.FG) :
    ∃ p : Ideal R, I ≤ p ∧ Maximal (fun p => ¬ p.FG) p := by
  refine zorn_le_nonempty₀ {p : Ideal R | ¬ p.FG}
    (fun s hs c j hj => ⟨sSup s, ?_, fun _ => le_sSup⟩) I h
  intro fg
  obtain ⟨p, hp, le⟩ := (Submodule.fg_iff_compact _).mp fg _ _
    ⟨j, hj⟩ c.directedOn (isLUB_sSup s) le_rfl
  exact hs hp (le.antisymm (le_sSup hp) ▸ fg)

private lemma small_sup {p : Ideal R} {x : R} (fg : (span {x} ⊔ p).FG) :
    ∃ s : Set R, s.Finite ∧ span s ≤ p ∧ p ≤ span {x} ⊔ span s := by
  obtain ⟨g, hg⟩ := fg
  change span (↑g : Set R) = _ at hg
  choose a b hb hab using fun y : g => mem_span_singleton_sup.mp
    (hg.le (subset_span (show (y : R) ∈ (↑g : Set R) from y.property)))
  refine ⟨_, Set.finite_range b, span_le.mpr (Set.range_subset_iff.mpr hb), ?_⟩
  refine le_trans (le_sup_right.trans hg.ge) (span_le.mpr fun y hy => ?_)
  exact mem_span_singleton_sup.mpr
    ⟨_, _, subset_span (Set.mem_range_self (⟨y, hy⟩ : g)), hab _⟩

variable [IsLocalRing R]

private lemma step_fg [IsNoetherianRing R] {p J : Ideal R} (hp : p.IsPrime)
    {x : R} (hx : x ∉ p) (hx' : x ∈ maximalIdeal R)
    (le : J ≤ p) (le' : p ≤ span {x} ⊔ J) : p ≤ J := by
  apply Submodule.le_of_le_smul_of_le_jacobson_bot p.fg_of_isNoetherianRing
    (maximalIdeal_le_jacobson ⊥)
  intro y hy
  obtain ⟨a, b, hb, rfl⟩ := mem_span_singleton_sup.mp (le' hy)
  have ha := (hp.mem_or_mem ((p.add_mem_iff_left (le hb)).mp hy)).resolve_right hx
  apply add_mem _ (mem_sup_left hb)
  rw [mul_comm]
  exact mem_sup_right (Submodule.smul_mem_smul hx' ha)

/-- A local ring with finitely generated maximal ideal that can be
approximated by faithfully flat Noetherian models is Noetherian.

Idea: if `p` is a maximal non-f.g. ideal then it's prime, strictly smaller
than the maximal ideal. Enlarge it to `p + (x)`, f.g., say `J + (x)` for
`J ≤ p` f.g. One should have `p = J` by Nakayama (primality: `p ≤ J + x p`).
We can't apply this directly because `p` isn't f.g., but we can do it in a
Noetherian model approximating the generators of `J`, `x`, and an arbitrary
test element of `p`. -/
theorem noetherian_of_approx (fg : (maximalIdeal R).FG)
    (h : ∀ s : Set R, s.Finite →
      ∃ (A : Type*) (_ : CommRing A) (_ : IsLocalRing A)
        (_ : IsNoetherianRing A) (f : A →+* R), f.FaithfullyFlat ∧ s ⊆ Set.range f) :
    IsNoetherianRing R := by
  refine ⟨fun I => ?_⟩
  by_contra hI
  obtain ⟨p, -, mp⟩ := max_not_fg I hI
  have hp := isOka_fg.isPrime_of_maximal_not mp
  obtain ⟨x, hx', hx⟩ := SetLike.exists_of_lt
    ((le_maximalIdeal hp.ne_top).lt_of_ne (fun e => mp.prop (e.symm ▸ fg)))
  have lt : p < span {x} ⊔ p := by
    rw [sup_comm]; exact Submodule.lt_sup_iff_notMem.mpr hx
  obtain ⟨s, fin, le, le'⟩ := small_sup (not_not.mp (mp.not_prop_of_gt lt))
  suffices span s = p from mp.prop (this ▸ Submodule.fg_span fin)
  refine le.antisymm (fun y hy => ?_)
  obtain ⟨A, _, _, _, f, ff, approx⟩ := h _ ((fin.insert x).insert y)
  obtain ⟨b, rfl⟩ := approx (Set.mem_insert _ _)
  obtain ⟨a, rfl⟩ := approx (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  let J := span (f ⁻¹' s)
  have e : J.map f = span s := by
    rw [map_span, Set.image_preimage_eq_of_subset]
    exact (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans approx)
  have retract (K : Ideal A) : (K.map f).comap f = K := by
    let := f.toAlgebra
    have : Module.FaithfullyFlat A R := ff
    exact K.comap_map_eq_self_of_faithfullyFlat (B := R)
  suffices p.comap f ≤ J from e.le (mem_map_of_mem f (this (show b ∈ p.comap f from hy)))
  apply step_fg (IsPrime.comap f) (show a ∉ p.comap f from hx)
      (fun u => hx' (u.map f))
  · rwa [← map_le_iff_le_comap, e]
  · rw [← retract (span {a} ⊔ J), Ideal.map_sup, e, map_span, Set.image_singleton]
    exact comap_mono le'

end CommAlg

open CategoryTheory AlgebraicGeometry

namespace OverPoint

variable {X Y : Scheme.{0}} (x : X.GeomPt)

private lemma ff_eval {A : Type} [CommRing A] [IsLocalRing A]
    (p : Y.pt A) [Flat p.hom] : p.evalOs.FaithfullyFlat := by
  have w : Sp.map p.evalOs ≫ (Y.ptOs p.support).hom = p.hom :=
    congrArg Scheme.pt.hom (p.ptOs_map_evalOs' _ rfl)
  have pb : IsPullback (𝟙 _) (Sp.map p.evalOs) p.hom (Y.ptOs p.support).hom :=
    IsPullback.mk' (by simp [w]) (fun _ _ _ h _ => by simpa using h)
      (fun _ a b e => ⟨a, Category.comp_id _, (cancel_mono (Y.ptOs p.support).hom).mp
        (by rw [Category.assoc, w, e])⟩)
  have fl : Flat (Sp.map p.evalOs) := MorphismProperty.of_isPullback pb inferInstance
  let := p.evalOs.toAlgebra
  have : Module.Flat (Y.Os p.support) A := Flat.SpecMap_iff.mp fl
  have : IsLocalHom (algebraMap (Y.Os p.support) A) :=
    inferInstanceAs (IsLocalHom p.evalOs)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

private lemma unram (f : Y ⟶ X) [Etale f] (y : Y) (z : X) (h : f y = z) :
    ∃ g : X.Os z →+* Y.Os y,
      f.pt (Y.ptOs y) = (X.ptOs z).map g ∧ g.EssFiniteType ∧
      (maximalIdeal _).map g = maximalIdeal _ := by
  subst z
  let := (f.mapOs y).toAlgebra
  have ft : Algebra.EssFiniteType (X.Os (f y)) (Y.Os y) :=
    LocallyOfFiniteType.stalkMap f y
  have : Algebra.FormallyUnramified (X.Os (f y)) (Y.Os y) :=
    FormallyUnramified.stalkMap f y
  have : IsLocalHom (algebraMap (X.Os (f y)) (Y.Os y)) :=
    inferInstanceAs (IsLocalHom (f.mapOs y))
  exact ⟨_, Scheme.pt_ptOs .., ft,
    Algebra.FormallyUnramified.map_maximalIdeal (R := X.Os (f y)) (S := Y.Os y)⟩

private lemma approx_ofOs (s : Set x.O) (fin : s.Finite) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (g : X.Os x.center →+* A)
      (l : A →+* x.O), g.EssFiniteType ∧ (maximalIdeal _).map g = maximalIdeal _ ∧
      l.comp g = x.ofOs ∧ l.FaithfullyFlat ∧ s ⊆ Set.range l := by
  choose j b hb using x.exists_ofStage
  obtain ⟨i, hi⟩ := (fin.image j).bddAbove
  let f := x.basis.map i
  let p := Sp.pt (x.ofStage i)
  have : Flat p.hom := inferInstanceAs (Flat (x.proj i))
  have hp : f.pt p = x.locPoint := Scheme.pt.ext (x.proj_map i)
  obtain ⟨g, hg, ft, m⟩ := unram f p.support x.center
    (by rw [← p.support_pt, hp, support_locPoint])
  refine ⟨_, _, _, g, p.evalOs, ft, m, ?_, ff_eval p, fun a ha => ?_⟩
  · apply Scheme.ptOs_map_injective x.center
    rw [ptOs_ofOs, ← Scheme.pt.map_map, ← hg, ← Scheme.pt.pt_map,
      Scheme.pt.ptOs_map_evalOs, hp]
  · have e : j a ≤ i := hi (Set.mem_image_of_mem j ha)
    refine ⟨_, (p.evalOs_germOs_top (Sp.global (x.stageMap _ _ e (b a)))).trans ?_⟩
    rw [Scheme.pt.evalΓ_global, Sp.toRingHom_pt, ofStage_stageMap, hb]

lemma map_maximalIdeal :
    (maximalIdeal _).map x.ofOs = maximalIdeal _ := by
  refine (map_maximalIdeal_le _).antisymm (fun z hz => ?_)
  obtain ⟨A, _, _, g, l, -, m, h, -, approx⟩ :=
    x.approx_ofOs _ (Set.finite_singleton z)
  obtain ⟨a, rfl⟩ := approx (Set.mem_singleton z)
  rw [← h, ← Ideal.map_map, m]
  exact mem_map_of_mem _ (show a ∈ maximalIdeal _ from fun u => hz (u.map _))

section
variable [IsNoetherianRing (X.Os x.center)]

theorem noetherian_O : IsNoetherianRing x.O := by
  apply noetherian_of_approx.{0,0}
  · rw [← x.map_maximalIdeal]
    exact Ideal.FG.map (fg_of_isNoetherianRing _) _
  · intro s fin
    obtain ⟨A, _, _, g, l, ft, -, -, ff, approx⟩ := x.approx_ofOs s fin
    let := g.toAlgebra
    have : Algebra.EssFiniteType (X.Os x.center) A := ft
    exact ⟨A, _, inferInstance, Algebra.EssFiniteType.isNoetherianRing (X.Os x.center) A,
      l, ff, approx⟩

theorem ringKrullDim_O : ringKrullDim x.O = ringKrullDim (X.Os x.center) := by
  have := x.noetherian_O
  let := x.ofOs.toAlgebra
  have : IsLocalHom (algebraMap (X.Os x.center) x.O) :=
    inferInstanceAs (IsLocalHom x.ofOs)
  have : Module.FaithfullyFlat (X.Os x.center) x.O := x.faithfullyFlat_ofOs
  have m : (maximalIdeal _).map (algebraMap (X.Os x.center) x.O) = _ := x.map_maximalIdeal
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal (X.Os x.center)), m,
    map_quotient_self, height_bot, add_zero]

end

theorem regular_O [IsRegularLocalRing (X.Os x.center)] : IsRegularLocalRing x.O := by
  have := x.noetherian_O
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [x.ringKrullDim_O, ← (isRegularLocalRing_iff _).mp inferInstance,
    ← x.map_maximalIdeal]
  exact Nat.cast_le.mpr (spanFinrank_map_le_of_fg _ (fg_of_isNoetherianRing _))

end OverPoint
end OAI.NumberTheory.Transcendence
