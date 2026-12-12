module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageFpqc
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Limits
import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomSmooth
import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Extensions: geometric-points test

In characteristic zero, with any of the kernels considered
in the papers, exactness on one geometric fiber suffices.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.AGp

variable {k L : Type} [Field k] [CharZero k] [Field L] [IsAlgClosed L]
variable {G H K : AGp (Sp k)} (f : G ⟶ H)

namespace Hom

variable (s : (Sp k).pt L)

open Topology TopologicalSpace

private lemma region {X : Type*} [TopologicalSpace X] {c : Set X} (hc : IsConstructible c)
    (x : X) : ∃ u, x ∈ u ∧ IsLocallyClosed u ∧ ∀ y ∈ u, x ∈ c ↔ y ∈ c := by
  induction hc using IsConstructible.empty_union_induction with
  | open_retrocompact u h _ =>
    by_cases hx : x ∈ u
    · exact ⟨u, hx, h.isLocallyClosed, fun _ hy => iff_of_true hx hy⟩
    · exact ⟨uᶜ, hx, h.isClosed_compl.isLocallyClosed, fun _ hy => iff_of_false hx hy⟩
  | union _ _ _ _ h k =>
    obtain ⟨u,hx,hu,h⟩ := h
    obtain ⟨v,hy,hv,k⟩ := k
    exact ⟨u ∩ v, ⟨hx,hy⟩, hu.inter hv, fun _ hw => or_congr (h _ hw.1) (k _ hw.2)⟩
  | compl _ _ h =>
    obtain ⟨u,hx,hu,h⟩ := h
    exact ⟨u,hx,hu,fun _ hy => not_congr (h _ hy)⟩

omit [CharZero k] in
lemma surjective_of_geom (h : Function.Surjective (f.pt s)) : Surjective f.alg.hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian H.alg.π
  have := QuasiCompact.compactSpace_of_compactSpace H.alg.π
  have hc : IsConstructible (Set.range f.alg.hom) := by
    rw [← Set.image_univ]
    exact f.alg.hom.isConstructible_image .univ
  refine ⟨fun x => ?_⟩
  obtain ⟨u,hx,hu,w⟩ := region hc x
  obtain ⟨y,hy⟩ := H.alg.π.exists_geom_of_locallyClosed s ⟨x,hx⟩ hu
  exact (w _ hy).mpr ((f.ac_mem_range ((H.rawEquiv s).symm y)).mp (h _))

lemma smooth_of_surjective [Surjective f.alg.hom] : Smooth f.alg.hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian H.alg.π
  have := G.cartier
  have := H.cartier
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨y,_,hy,_⟩ := H.alg.π.exists_height_eq_height_add_coheight (f.alg.hom x)
  obtain ⟨z,rfl⟩ := f.alg.hom.surjective y
  rw [f.smoothAt_iff_zero, Subsingleton.elim (G.alg.π x) (G.alg.π z),
    ← f.smoothAt_iff_zero]
  have := (H.alg.π.smoothAt (f.alg.hom z)).isDomain
  have := G.alg.π.isRegularLocalRing z
  let : Field (H.alg.X.Os (f.alg.hom z)) := (Scheme.isField_os_of_isMax hy).toField
  have : CharZero (H.alg.X.Os (f.alg.hom z)) :=
    charZero_of_injective_ringHom (H.alg.π.pt (H.alg.X.ptOs _)).toRingHom.injective
  have hf := f.alg.hom.fpAt z
  exact ⟨hf, RingHom.FormallySmooth.of_regular (f := f.alg.hom.mapOs z) hf.essFiniteType⟩

lemma ext_at_geom {f g : G ⟶ H} (h : ∀ x, f.pt s x = g.pt s x) : f = g := by
  have := G.cartier
  have := Smooth.isReduced G.alg.π
  apply alg_injective
  exact SFT.Hom.ext_geom s (fun x => by rw [alg_pt, alg_pt, h])

lemma mono_of_geom (h : Function.Injective (f.pt s)) : Mono f :=
  ⟨fun _ _ e => ext_at_geom s (fun x => h (congr_pt e x))⟩

lemma isIso_of_geom (h : Function.Bijective (f.pt s)) : IsIso f := by
  have := f.mono_of_geom s h.1
  have := f.surjective_of_geom s h.2
  have := f.smooth_of_surjective
  have := Flat.isIso_of_surjective_of_mono f.alg.hom
  have := SFT.isIso_of_hom f.alg
  exact isIso_of_alg _

end Hom

variable {i : G ⟶ H} {p : H ⟶ K}

private lemma left_exact_of_geom (s : (Sp k).pt L)
    (hi : Function.Injective (i.pt s)) (h : Function.Exact (i.pt s) (p.pt s)) :
    FF.LeftExact i p := by
  have := i.mono_of_geom s hi
  have h0 : i ≫ p = 0 :=
    Hom.ext_at_geom s (fun _ => (h _).mpr ⟨_, rfl⟩)
  let t := trivialGp (Sp k)
  have sq := IsPullback.of_hasPullback p (0 : t ⟶ K)
  let a := pullback.fst p (0 : t ⟶ K)
  have ha : a ≫ p = 0 := by simpa using sq.w
  let j := sq.lift i 0 (by simp [h0])
  have eq : j ≫ a = i := sq.lift_fst ..
  have : IsIso j := by
    refine Hom.isIso_of_geom _ s ⟨?_, ?_⟩
    · intro x y e
      apply hi
      rw [← eq]
      exact congrArg (a.pt s) e
    · intro x
      obtain ⟨y,hy⟩ := (h _).mp (show p.pt _ (a.pt _ x) = 0 from congr_pt ha x)
      exact ⟨y, (ptPullback sq).ext ((congr_pt eq y).trans hy)
        (Subsingleton.elim (α := t.pt s) _ _)⟩
  refine ⟨pt_injective i, ?_⟩
  intro R _ r x
  constructor
  · intro hx
    obtain ⟨y,hy,-⟩ := (ptPullback sq).surj x 0 hx
    obtain ⟨z,rfl⟩ := (bijective_pt j r).surjective y
    exact ⟨z, (congr_pt eq z).symm.trans hy⟩
  · rintro ⟨y,rfl⟩
    exact congr_pt h0 y

/-- The geometric points criterion. Use with `FF.SpecialLocal.vector`,
`.torus`, `.prod`. In particular, for k algebraically closed we can test
ordinary group exactness on k-points. -/
theorem extension_iff_geom (special : FF.SpecialLocal G) (s : (Sp k).pt L) :
    Extension i p ↔
      Function.Injective (i.pt s) ∧ Function.Exact (i.pt s) (p.pt s) ∧
        Function.Surjective (p.pt s) := by
  constructor
  · exact fun h => ⟨h.inj s, h.exact s, h.surj s⟩
  · rintro ⟨hi,h,hp⟩
    have := p.surjective_of_geom s hp
    have := p.smooth_of_surjective
    exact (left_exact_of_geom s hi h).extension special

end OAI.NumberTheory.Transcendence.AGp
