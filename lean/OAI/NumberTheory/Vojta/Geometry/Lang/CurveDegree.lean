module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.PrimitiveElement
import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Vojta.Noetherian

/-!
# Degrees on curves

Geometry lemmas for the specialization argument. In particular:
* proper closed boundaries on smooth projective curves in
  characteristic zero are SNC (here deduced using log resolution);
* a nonzero section cannot vanish at a closed point of degree exceeding
  the geometric degree of the bundle.
-/

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry.Lang
open Numerical

attribute [local instance low] IsProjective.isProper

variable {k : Type} [Field k] {C : Scheme.{0}}
variable (c : C ⟶ Sp k)

include c in
private lemma dim_one [Nonempty C] [SmoothOfRelativeDimension 1 c] :
    topologicalKrullDim C = 1 := by
  obtain ⟨sm, h⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 c)
  simpa using Pure.dim (show Pure c 1 from h)

section curve
variable [IsIntegral C]
variable [SmoothOfRelativeDimension 1 c]

include c

public lemma curve_nontrivial : Nontrivial C :=
  nontrivial_of_dim (by rw [dim_one c]; exact zero_lt_one)

variable [IsProjective c]

public lemma curve_finite {D : Set C} (h : IsClosed D) (h' : D ≠ Set.univ) :
    D.Finite ∧ D ⊆ closedPoints C := by
  have := IsProjective.isProper c
  have := LocallyOfFiniteType.jacobsonSpace c
  have := isNoetherian_of_finiteType c
  exact OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve (dim_one c) h h'

public lemma curve_snc [CharZero k] {D : Set C} (h : IsClosed D) (h' : D ≠ Set.univ) :
    SNC c D := by
  obtain ⟨V, f, hf⟩ := exists_resolves c h h'
  have := hf.integral
  have := hf.projective
  have := IsProper.of_comp f c
  have : IsIso f :=
    isIso_of_range_subset_isoLocus .of_id_fst (by
      rintro x -
      have : IsDomain (C.Os x) := inferInstanceAs (IsDomain (C.presheaf.stalk x))
      have : ValuationRing (C.presheaf.stalk x) :=
        OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.valuation_stalk c x
      exact hf.birat.mem_isoLocus_of_valuationRing x)
  have sn := hf.snc.precomp (inv f)
  rwa [IsIso.inv_hom_id_assoc, show inv f ⁻¹' f ⁻¹' D = (inv f ≫ f) ⁻¹' D from rfl,
    IsIso.inv_hom_id] at sn

public lemma curve_finMap {Z : Scheme.{0}} (f : C ⟶ Z) [IsProper f]
    (nc : ∃ x y, f x ≠ f y) :
    IsFinite f := by
  suffices LocallyQuasiFinite f from .of_isProper_of_locallyQuasiFinite _
  refine .of_finite_preimage_singleton f fun z => ?_
  by_cases hz : IsClosed ({z} : Set Z)
  · refine (curve_finite c (hz.preimage f.continuous) (fun eq => ?_)).1
    obtain ⟨x, y, h⟩ := nc
    have w (v : C) : f v = z := eq.ge (Set.mem_univ v)
    exact h ((w x).trans (w y).symm)
  refine (Set.finite_singleton (genericPoint C)).subset fun x hx => ?_
  have hx : f x = z := hx
  subst z
  rw [← Set.image_singleton] at hz
  by_contra hn
  have hc := (curve_finite c (isClosed_closure (s := {x}))
    (fun h => hn (IsGenericPoint.eq h (genericPoint_spec C)))).2 (subset_closure rfl)
  exact hz (f.isClosedMap _ hc)

end curve

/-- Geometric degree on the curve. -/
public noncomputable def geomDegree (L : C.Line) : ℤ :=
  degree ((geomProj c).lineMap L)

private lemma card_le_zeros {X : Scheme.{0}} {s : X.Raw}
    (hf : FiniteZeros s) {ι : Type} [Fintype ι] (x : ι → X)
    (inj : Function.Injective x) (h : ∀ i, ¬ IsUnit (s (x i))) :
    Fintype.card ι ≤ zeros s := by
  have z (i) : vanishing s (x i) ≠ 0 := mt (vanishing_eq_zero _).mp (h i)
  change _ ≤ ∑ᶠ y, (vanishing s y).toNat
  rw [finsum_eq_sum_of_support_subset (s := hf.finite.toFinset)]
  · rw [← Finset.card_univ, ← Finset.card_map (f := (⟨x, inj⟩ : ι ↪ X))]
    refine (Finset.card_le_card (t := hf.finite.toFinset) ?_).trans ?_
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hy
      exact (Set.Finite.mem_toFinset _).mpr (z i)
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun y hy => ?_
    exact ENat.toNat_pos ((Set.Finite.mem_toFinset _).mp hy) (hf.length y).ne
  intro y hy
  exact (Set.Finite.mem_toFinset _).mpr (fun e => hy (congrArg ENat.toNat e))

variable [SmoothOfRelativeDimension 1 c] [IsProjective c] [GeometricallyIntegral c]

local instance geom_integral : IsIntegral (geom c) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback ..)

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

local instance : SmoothOfRelativeDimension 1 (geomπ c) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback ..) inferInstance

public lemma geomDegree_mul (L M : C.Line) :
    geomDegree c (L * M) = geomDegree c L + geomDegree c M := by
  rw [geomDegree, map_mul, degree_mul (geomπ c) (dim_one (geomπ c))]
  rfl

public lemma geomDegree_pow (L : C.Line) (n : ℕ) :
    geomDegree c (L ^ n) = n * geomDegree c L := by
  induction n with
  | zero =>
    have := geomDegree_mul c 1 L
    rw [one_mul] at this
    rw [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, geomDegree_mul, ih, Nat.cast_succ, add_mul, one_mul]

private lemma geometric_zeros {L : C.Line} {s : C.Raw} (hs : L.Reg s)
    (hne : ∃ x, IsUnit (s x)) :
    FiniteZeros ((geomProj c).rawMap s) ∧
    geomDegree c L = zeros ((geomProj c).rawMap s) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, rfl⟩ := (geomProj c).surjective x
  have hn : (geomProj c).rawMap s ≠ 0 := fun h =>
    ((geomProj c).isUnit_rawMap s y |>.mpr hx).ne_zero (congrFun h y)
  have d := dim_one (geomπ c)
  exact ⟨finiteZeros (geomπ c) d.le (hs.pull _) hn,
    degree_eq_zeros (geomπ c) d (hs.pull _) hn⟩

public lemma geomDegree_mono {L M : C.Line} (h : QEff (M / L)) :
    geomDegree c L ≤ geomDegree c M := by
  obtain ⟨n, hn, _, hs, hne⟩ := h
  have he : 0 ≤ geomDegree c ((M / L) ^ n) := by
    rw [(geometric_zeros c hs hne).2]; positivity
  rw [geomDegree_pow] at he
  rw [← div_mul_cancel M L, geomDegree_mul]
  exact le_add_of_nonneg_left (nonneg_of_mul_nonneg_right he (by positivity))

/-- A nonzero section cannot vanish at a point of degree exceeding
the degree of the bundle. All conjugates would be zeroes. -/
public lemma detect [CharZero k] {L : C.Line} {s : C.Raw}
    (hs : L.Reg s) (hne : ∃ x, IsUnit (s x))
    {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K] (t : Sp K ⟶ C) [Mono t]
    (ht : t ≫ c = Sp.map (algebraMap k K)) (hd : geomDegree c L < Module.finrank k K)
    (x : Sp K) :
    IsUnit (s (t x)) := by
  by_contra h
  choose p pf ps using fun σ : K →ₐ[k] AlgebraicClosure k =>
    (IsPullback.of_hasPullback c (geomBase k)).exists_lift (Sp.map σ.toRingHom ≫ t)
      (𝟙 _) (by
        rw [Category.assoc, ht, ← Sp.map_comp, Category.id_comp]
        exact congrArg Sp.map σ.comp_algebraMap)
  obtain ⟨hf, eq⟩ := geometric_zeros c hs hne
  rw [eq, ← AlgHom.card k K (AlgebraicClosure k), Int.ofNat_lt] at hd
  let q (σ) : (geom c).pt (AlgebraicClosure k) := ⟨p σ⟩
  have rat (σ) : (geomπ c).pt (q σ) = Sp.pt (RingHom.id _) :=
    Scheme.pt.ext ((ps σ).trans Sp.map_id.symm)
  refine hd.not_ge (card_le_zeros hf (fun σ => (q σ).support) ?_ ?_)
  · intro σ τ e
    have e' : p σ = p τ :=
      congrArg Scheme.pt.hom (Scheme.pt.rational_ext _ (rat σ) (rat τ) e)
    have w : Sp.map σ.toRingHom = Sp.map τ.toRingHom := by
      rw [← cancel_mono t, ← pf, ← pf, e']
    have r := congrArg Sp.pre w
    rw [Sp.pre_map, Sp.pre_map] at r
    exact AlgHom.ext (RingHom.ext_iff.mp r)
  intro σ
  have e : geomProj c ((q σ).support) = t x := by
    change (p σ ≫ _) _ = _
    erw [pf, Scheme.Hom.comp_apply]
    exact congrArg t (Subsingleton.elim ..)
  rwa [(geomProj c).isUnit_rawMap, e]

end OAI.NumberTheory.Vojta.Geometry.Lang
