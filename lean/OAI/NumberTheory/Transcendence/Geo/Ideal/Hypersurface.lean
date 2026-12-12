module

public import OAI.NumberTheory.Transcendence.Geo.Point.AChart
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.PD.Equations
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-!
# Cutting by a single raw

`IsHypersurface i s` describes a closed immersion by one equation.
We impose no regularity on this equation itself — in particular it may
come from a line bundle (`exists_isHypersurface`).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- Hypersurface cut by equation `s`. No Cartier condition. -/
structure IsHypersurface (i : Y ⟶ X) (s : X.Raw) : Prop where
  closed : IsClosedImmersion i
  stalk (x : X) : i.ker.stalk x = Ideal.span {s x}

namespace IsHypersurface

variable {T : Scheme.{u}} {i : Y ⟶ X} {s : X.Raw} (h : IsHypersurface i s)

include h

lemma le_ker_iff (a : T ⟶ X) : i.ker ≤ a.ker ↔ a.rawMap s = 0 := by
  simp only [le_ker_iff_stalk, h.stalk, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
    funext_iff, rawMap_apply, Pi.zero_apply]

lemma eq_zero : i.rawMap s = 0 :=
  (h.le_ker_iff i).mp le_rfl

lemma eval_zero {A : Type u} [CommRing A] [IsLocalRing A] (y : Y.pt A) :
    (i.pt y).eval s = 0 := by
  rw [pt.eval_pt, h.eq_zero, map_zero]

lemma lift (a : T ⟶ X) (ha : a.rawMap s = 0) : ∃ b, b ≫ i = a :=
  have := h.closed
  ⟨_, IsClosedImmersion.lift_fac _ _ ((h.le_ker_iff a).mpr ha)⟩

lemma mem_range_pt_iff {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A) :
    x ∈ Set.range i.pt ↔ x.eval s = 0 := by
  have := h.closed
  rw [Set.mem_range, ← IdealSheafData.eval_ker_eq_bot_iff, IdealSheafData.eval_eq, h.stalk,
    Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot, pt.eval_def]

lemma mem_support_iff (x : X) : x ∈ i.ker.support ↔ ¬ IsUnit (s x) := by
  rw [IdealSheafData.mem_support_iff_stalk_ne_top, h.stalk, Ne, Ideal.span_singleton_eq_top]

lemma mem_range_iff (x : X) : x ∈ Set.range i ↔ ¬ IsUnit (s x) := by
  have := h.closed
  rw [← h.mem_support_iff, ← SetLike.mem_coe, support_ker,
    i.isClosedEmbedding.isClosed_range.closure_eq]

lemma nonunit (y : Y) : ¬ IsUnit (s (i y)) :=
  (h.mem_range_iff _).mp ⟨y, rfl⟩

lemma compl : i.ker.support.compl = X.unitOpen s := by
  refine le_antisymm (le_unitOpen.mpr fun x hx ↦ ?_) ?_
  · exact by_contra fun hn ↦ hx ((h.mem_support_iff _).mpr hn)
  · exact fun x hx hx' ↦ (h.mem_support_iff _).mp hx' (isUnit_of_mem_unitOpen hx)

lemma of_mul_unit {t u : X.Raw} (hu : ∀ x, IsUnit (u x)) (ht : s = t * u) :
    IsHypersurface i t := by
  refine ⟨h.closed, fun x ↦ ?_⟩
  rw [h.stalk, ht, Pi.mul_apply, Ideal.span_singleton_mul_right_unit (hu x)]

variable {X' Y' : Scheme.{u}} {i' : Y' ⟶ X'} {a : X' ⟶ X}

lemma pull {b : Y' ⟶ Y} (sq : IsPullback b i' i a) :
    IsHypersurface i' (a.rawMap s) := by
  have := h.closed
  refine ⟨MorphismProperty.of_isPullback sq h.closed, fun x ↦ ?_⟩
  rw [IdealSheafData.ker_of_closed_pullback sq.flip, IdealSheafData.stalk_comap, h.stalk,
    Ideal.map_span, Set.image_singleton, rawMap_apply]

lemma exists_pullback (h' : IsHypersurface i' (a.rawMap s)) :
    ∃ b, IsPullback b i' i a := by
  have := h.closed
  have := h'.closed
  obtain ⟨b,e⟩ := h.lift (i' ≫ a)
    (by rw [comp_rawMap, RingHom.comp_apply, h'.eq_zero])
  refine ⟨b, (isPullback_of_isClosedImmersion _ _ _ _ e.symm
    (IdealSheafData.ext_stalk fun x ↦ ?_)).flip⟩
  rw [IdealSheafData.stalk_comap, h.stalk, Ideal.map_span, Set.image_singleton,
    h'.stalk, rawMap_apply]

end IsHypersurface

lemma rawMap_rinv (f : Y ⟶ X) (s : X.Raw) :
    f.rawMap (X.rinv s) = Y.rinv (f.rawMap s) := by
  funext y
  simp only [rinv, rawMap_apply]
  by_cases h : IsUnit (s (f y))
  · apply (h.map (f.mapOs y)).mul_left_cancel
    rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one,
      Ring.mul_inverse_cancel _ (h.map (f.mapOs y))]
  · rw [Ring.inverse_non_unit _ h, map_zero, Ring.inverse_non_unit]
    rwa [isUnit_map_iff]

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.LineBundle

open AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} {L : X.Line} {s t : X.Raw} {x : X}

lemma RegAt.rinv (hs : L.RegAt x s) (hu : IsUnit (s x)) :
    L⁻¹.RegAt x (X.rinv s) := by
  refine RegAt.of_mul ?_ hs hu
  rw [mul_inv_cancel]
  exact RegAt.congr (regAt_one X.𝒪 x)
    ((hs.eventually_isUnit hu).mono fun _ h ↦ (mul_rinv h).symm)

lemma RegAt.mul_rinv (hs : L.RegAt x s) (ht : L.RegAt x t) (hu : IsUnit (t x)) :
    X.RegAt x (s * X.rinv t) := by
  have := hs.mul (ht.rinv hu)
  rw [mul_inv_cancel] at this
  exact this.scheme

lemma Reg.exists_isHypersurface (hs : L.Reg s) :
    ∃ (Y : Scheme.{0}) (i : Y ⟶ X), i.IsHypersurface s := by
  obtain ⟨I,hI⟩ := IdealSheafData.exists_ideal_line hs
  exact ⟨_, I.subschemeι, inferInstance, by rwa [I.ker_subschemeι]⟩

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.SFT

lemma exists_isHypersurface {S : Scheme.{0}} (X : SFT S)
    {L : X.X.Line} {s : X.X.Raw} (hs : L.Reg s) :
    ∃ (Y : SFT S) (i : Y ⟶ X), i.hom.IsHypersurface s := by
  obtain ⟨I,hI⟩ := Scheme.IdealSheafData.exists_ideal_line hs
  exact ⟨_, X.closedImm I, inferInstance, by rwa [ker_closedImm]⟩

end AlgebraicGeometry.SFT
