module

public import OAI.NumberTheory.Vojta.Geometry.OpenHeight.ClosedPoints
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilProperties
public import OAI.NumberTheory.Vojta.Geometry.Counting.TruncatedCount
public import OAI.NumberTheory.Vojta.Geometry.Numerical.SlopeBounds
public import OAI.NumberTheory.Vojta.Geometry.Lang.FinitenessCriterion
import OAI.NumberTheory.Vojta.Geometry.Lang.IntegralLifts
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry
namespace ReductionModel

open OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {π : X ⟶ Sp K}

lemma generic_base (S : Finset (FinPlace K)) :
    IsGenericInclusion (Sp.map (countingBase S).val.toRingHom) := by
  let a := (countingBase S).val.toRingHom
  have : IsPreimmersion (Sp.map a) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors (countingBase S))
  have : IsDominant (Sp.map a) := dominant_Sp a Subtype.val_injective
  exact IsGenericInclusion.of_isDominant (Sp.map a)

/-- Extend the generic inclusion to a prescribed neighborhood at good places. -/
lemma lift_open {S : Finset (FinPlace K)} {U : (Sp (countingBase S)).Opens}
    (i : Sp K ⟶ U.toScheme) (hi : i ≫ U.ι = Sp.map (countingBase S).val.toRingHom) :
    ∀ᶠ w : FinPlace K in cofinite, ∃ g, Sp.map (finRing w).subtype ≫ g = i := by
  let A := countingBase S
  let a := A.val.toRingHom
  let z := IsLocalRing.closedPoint K
  have : (Sp.map a) z ∈ U := by
    rw [← hi]
    exact (i z).property
  obtain ⟨_, ⟨f, rfl⟩, hf, hf'⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).exists_subset_of_mem_open
      this U.isOpen
  have fn : a f ≠ 0 := by
    change a f ∉ z.asIdeal at hf
    intro h
    exact hf (h.symm ▸ z.asIdeal.zero_mem)
  filter_upwards [S.eventually_cofinite_notMem,
    Place.eventually_iff_fin.mp (Place.eventually_one fn)]
      with w hw hv
  let b := a.codRestrict (finRing w) (fun x => x.property w hw)
  have unit := (val_unit w (b f)).mpr hv.ge
  have e : Set.range (Sp.map b) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    refine hf' ?_
    change b f ∉ PrimeSpectrum.asIdeal x
    intro h
    exact (PrimeSpectrum.isPrime x).ne_top (Ideal.eq_top_of_isUnit_mem _ h unit)
  refine ⟨IsOpenImmersion.lift _ _ e, ?_⟩
  rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Sp.map_comp, hi]
  rfl

public lemma admissible (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
    {P : Set (Sp K ⟶ X)} (hP : Lang.Admissible π D P) :
    ∃ C : ℝ, ∀ x : X.pt K, x.hom ∈ P → M.count D x ≤ C := by
  by_cases hd : D = ∅
  · subst D
    exact ⟨0, fun x _ => (M.count_empty x).le⟩
  have := countingBase_finiteType M.S
  have := Algebra.FiniteType.isNoetherianRing ℤ (countingBase M.S)
  obtain ⟨U, i, hi, h⟩ := hP.exists_lifts hd (generic_base M.S) M.model M.j
    M.pb.w isClosed_closure (M.preimage_boundary D hD).subset
  let S := {w | ∃ x : X.pt K, x.hom ∈ P ∧ M.contact D x w}
  have hs : S.Finite := by
    refine (eventually_cofinite.mp (lift_open i hi)).subset ?_
    rintro w ⟨x, hx, hc⟩ ⟨g, hg⟩
    obtain ⟨s, -, e, avoid⟩ := h x.hom hx
    let y : M.Y.pt (finRing w) := ⟨g ≫ s⟩
    have hy : y.map (finRing w).subtype = M.j.pt x := by
      apply Scheme.pt.ext
      change Sp.map _ ≫ g ≫ s = x.hom ≫ M.j
      rw [← Category.assoc, hg, e]
    exact avoid _ ((M.contact_iff D x hc.1 y hy).mp hc)
  refine ⟨(∑ w ∈ hs.toFinset, |Real.log w.asIdeal.absNorm|) / Module.finrank ℚ K,
    fun x hx => ?_⟩
  unfold count
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset)]
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => ?_) (by positivity)
    split
    · exact le_abs_self _
    · exact abs_nonneg _
  · exact fun w hw => hs.mem_toFinset.mpr ⟨x, hx, of_not_not fun hn => hw (ite_eq_right hn)⟩

end ReductionModel

attribute [local instance] IsProjective.isProper

public theorem numberFieldFiniteness_of_heightBound (B : ClosedPointOpenHeightBound) (hs : HeightSpec) (cs : CountSpec)
    (ts : PositiveGeometricThreshold) : Lang.NumberFieldFiniteness := by
  intro K _ _ X π _ _ _ D hD hD' hl P hP hp
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨H, hamp⟩ := IsProjective.exists_isAmple π
  obtain ⟨hH, hh⟩ := hs.exists_height π H
  obtain ⟨c, hc, hct⟩ := exists_between (ts π D hD hD' hl H hamp).pos
  obtain ⟨M⟩ := cs.exists_model π
  obtain ⟨C₁, h₁⟩ := B π D hD hD' hl H hamp hH hh M 1 le_rfl c hc hct
  obtain ⟨C₂, h₂⟩ := M.admissible hD hP
  have hf := hs.northcott (F := K) π hh hamp ((logDiscr K + C₂ + C₁) / c)
  refine (hf.image Scheme.pt.hom).subset ?_
  intro x hx
  let p : X.pt K := ⟨x⟩
  have : Mono (x ≫ π) := (hP.rational x hx).symm ▸ (inferInstance : Mono (𝟙 _))
  have : Mono p.hom := mono_of_mono x π
  refine ⟨p, (le_div_iff₀' hc).mpr ?_, rfl⟩
  exact (h₁ p (hp x hx _) (by simp)).trans
    (add_le_add_left (add_le_add_right (h₂ p hx) _) _)

end OAI.NumberTheory.Vojta.Geometry
