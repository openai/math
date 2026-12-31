module

public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.FundamentalCurve.NuLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Nu.Natural
import OAI.NumberTheory.Langlands.UnlambdaLemmas
import OAI.NumberTheory.Langlands.MotionDensity
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.Conjugacy.Rigid
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The separate place measures determine time

Supplement to recovery of Euler data (P2 rec:trace).
One reads the factors from the place measures using the time projection.
Here we show naturality even if the time projection is forgotten
(it is determined by the place measures themselves).
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.PulseCheck

open MeasureTheory.Langlands

set_option autoImplicit false

/-- Time changes by a constant factor. -/
private theorem slope {G H : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group H] [TopologicalSpace H] (f : TimeGroup G →ₜ* TimeGroup H) :
    ∃ a : ℝ, ∀ z, (f z).1.toAdd = z.1.toAdd * a := by
  have npos (g : G) : (f (1, g)).1.toAdd ≤ 0 := by
    have hc : Continuous (fun k : G => (f (1, k)).1.toAdd) := by fun_prop
    obtain ⟨k, hk⟩ := hc.exists_forall_ge (by simp)
    have h := hk (g * k)
    rw [show (1, g * k) = (1, g) * ((1, k) : TimeGroup G) by simp,
      map_mul, Prod.fst_mul, toAdd_mul] at h
    exact add_le_iff_nonpos_left.mp h
  let r : ℝ →+ ℝ :=
    { toFun t := (f (.ofAdd t, 1)).1.toAdd
      map_zero' := by change (f 1).1.toAdd = _; simp
      map_add' x y := by rw [← toAdd_mul, ← Prod.fst_mul, ← map_mul]; simp }
  have hc : Continuous r := by unfold r; dsimp; fun_prop
  refine ⟨r 1, ?_⟩
  rintro ⟨t, g⟩
  have h := npos g⁻¹
  rw [show (1, g⁻¹) = ((1, g) : TimeGroup G)⁻¹ by simp, map_inv, Prod.fst_inv,
    toAdd_inv, neg_nonpos] at h
  dsimp
  rw [show (t, g) = (t, 1) * (1, g) by simp, map_mul, Prod.fst_mul, toAdd_mul,
    (npos g).antisymm h, add_zero]
  change r t.toAdd = _
  simpa using map_real_smul r hc t.toAdd 1

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {L : Type} [Group L] [TopologicalSpace L] [GalCompact L] [Stabilizers L]
  {κ : ClosureHom ℚ F}

section

/-!
Support of place measures and recovery of the tags.
-/

open _root_.MeasureTheory TimeGroup

private lemma support_subset_avg {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (μ : Measure (TimeGroup G)) :
    μ.support ⊆ (conjAvg μ).support := by
  let f (p : TimeGroup G × G) := (1, p.2) * p.1 * (1, p.2)⁻¹
  have hf : Continuous f := by fun_prop
  intro z hz
  rw [Measure.support_eq_forall_isOpen]
  intro s h hs
  rw [conjAvg, mapOrZero_eq_map hf.aemeasurable, Measure.map_apply hf.measurable hs.measurableSet]
  have hin : (z, 1) ∈ f ⁻¹' s := by
    change 1 * z * 1⁻¹ ∈ s
    simpa using h
  obtain ⟨u, v, hu, hv, hzu, hv1, huv⟩ := isOpen_prod_iff.mp (hs.preimage hf) _ _ hin
  refine lt_of_lt_of_le ?_ (measure_mono huv)
  rw [Measure.prod_prod, CanonicallyOrderedAdd.mul_pos]
  exact ⟨(Measure.mem_support_iff_forall z).mp hz _ (hu.mem_nhds hzu),
    hv.measure_pos _ ⟨1, hv1⟩⟩

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Tag sets are identified by the support, off the identity. -/
private theorem support (v : Place F) (z : ZF K ι) :
    z ∈ Nu.tags K ι v ↔ z = 1 ∨ z ∈ (nu K ι v).support := by
  constructor
  · rintro ⟨x, rfl, hz⟩
    refine or_iff_not_imp_left.mpr fun hne => ?_
    rw [nu_eq]
    have hac : x.fieldContact ι ≪ unlambda (x.fieldContact ι) :=
      Measure.ae_le_iff_absolutelyContinuous.mp (ae_unlambda _).ge
    exact support_subset_avg _ (hac.support_mono
      (((x.good_fieldContact ι).support hne).mpr hz))
  · let P := Prolong.std K ι v
    rintro (rfl | h)
    · exact ⟨P.pt, P.place, one_mem _⟩
    · -- As in Nu.ae_label.
      refine Measure.support_subset_of_isClosed (Nu.isClosed_tags ..) ?_ h
      rw [nu, ae_unlambda]
      change conjAvg (P.pt.fieldContact ι) (Nu.tags K ι v)ᶜ = 0
      have hm := (Nu.isClosed_tags K ι v).measurableSet.compl
      rw [conjAvg_apply _ hm]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      rw [← Measure.map_apply (by fun_prop) hm, ← PlacePt.fieldContact_smul]
      let y := ZF.subtype K ι (1, g) • P.pt
      exact ae_iff.mp ((y.good_fieldContact ι).ae_mem.mono fun _ hz =>
        ⟨y, (P.pt.place_smul ..).trans P.place, hz⟩)

variable [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [HasContact L]

private theorem tags (f : ZF K ι ≃ₜ* ZF L κ) (v : Place F)
    (h : (nu K ι v).map f = nu L κ v) (z : ZF K ι) :
    z ∈ Nu.tags K ι v ↔ f z ∈ Nu.tags L κ v := by
  rw [support, support, ← h, GoodContact.support_map]
  · simp
  · exact f.toHomeomorph.isProperMap

end

section

/-!
An absolute Galois group of a number field admits elements not conjugate to
their inverse. We use suitable cyclotomic quotients of large odd prime
conductor, whose Galois groups are cyclic of unbounded order.
-/

variable (N Ω : Type*) [Field N] [NumberField N] [Field Ω] [Algebra N Ω]
  [IsAlgClosure N Ω]

open IsCyclotomicExtension Module

private theorem unreal : ∃ σ : Gal(Ω/N), ¬ IsConj σ σ⁻¹ := by
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (finrank ℚ N * 2 + 2)
  let := Fact.mk hp
  let E := CyclotomicField p N
  let : IsGalois N E := isGalois ({p} : Set ℕ) N E
  have hζ := zeta_spec p N E
  have hcyc : IsCyclic Gal(E/N) := isCyclic_of_injective _ (hζ.autToPow_injective N)
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed N
  let ι : E →ₐ[N] Ω := IsAlgClosed.lift
  let := ι.toRingHom.toAlgebra
  have : IsScalarTower N E Ω := .of_algebraMap_eq (fun x => (ι.commutes x).symm)
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective Ω g
  refine ⟨σ, fun h => ?_⟩
  have hgg := (AlgEquiv.restrictNormalHom E).map_isConj h
  rw [map_inv, hσ] at hgg
  have hgg := hζ.autToPow_injective N
    (isConj_iff_eq.mp ((hζ.autToPow N).map_isConj hgg))
  have hle : finrank N E ≤ 2 := by
    rw [← IsGalois.card_aut_eq_finrank, ← hg]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by
      rw [sq]; nth_rw 1 [hgg]; exact inv_mul_cancel g))
  have habs := hζ.lcm_totient_le_finrank hζ
    (Polynomial.cyclotomic.irreducible_rat (by simpa using hp.pos))
  rw [Nat.lcm_self, Nat.totient_prime hp, ← finrank_mul_finrank ℚ N] at habs
  have := habs.trans (Nat.mul_le_mul_left _ hle)
  omega

end

section

/-!
## No time reversal on the Frobenius slices

Variation of `Frobenius` (`gal_rule`, `galois_characterization`).
-/

open _root_.Filter

variable {E : Type} [Group E] [TopologicalSpace E] [DiscreteTopology E]

private lemma one_class [PrimeDistribution K] (φ : ZF K ι →ₜ* E) :
    ∀ᶠ v in cofinite, ∀ x ∈ frobs K ι v, ∀ y ∈ frobs K ι v, IsConj (φ x) (φ y) := by
  have h := PrimeDistribution.small (K := K) ι (U := {k | φ (1, k) = 1})
    ((isOpen_discrete {1}).preimage (φ.continuous.comp
      (continuous_const.prodMk continuous_id)) |>.mem_nhds (map_one φ))
  filter_upwards [h] with v hv x hx y hy
  exact isConj_map_frobs φ.toMonoidHom hv hx hy

variable [StabProjection K] [StabProjection L]

variable (K ι L κ) in
private lemma joint_lift (v : FinPlace F) :
    ∃ x ∈ frobs K ι v, ∃ y ∈ frobs L κ v, ZF.gal K ι x = ZF.gal L κ y := by
  let P := Prolong.std K ι v
  let Q := Prolong.std L κ v
  obtain ⟨z, hz, ht⟩ := (P.times _).mp v.toPlace.period_mem_times
  let x : P.D := ⟨z, hz⟩
  have e : Set.range (P.toGal.prod P.time) = Set.range (Q.toGal.prod Q.time) := by
    rw [StabProjection.range_eq, StabProjection.range_eq]
  obtain ⟨y, hy⟩ := e.le (Set.mem_range_self x)
  refine ⟨x, ⟨ht, _, P.place, hz⟩, y, ⟨?_, _, Q.place, y.property⟩, ?_⟩
  · have h : Q.time y = P.time x := congrArg Prod.snd hy
    exact (congrArg Multiplicative.toAdd h).trans ht
  · have h : Q.toGal y = P.toGal x := congrArg Prod.fst hy
    rw [← P.galMap_toGal, ← Q.galMap_toGal, h, Prolong.std_loc, Prolong.std_loc]

variable [PrimeDistribution K] [PrimeDistribution L]
  (f : ZF K ι →ₜ* ZF L κ)

private lemma inverse_finite [Finite E]
    (anti : ∀ v x, x ∈ frobs K ι v → (f x)⁻¹ ∈ frobs L κ v)
    (r : AbsGal F →ₜ* E) (z : ZF K ι) :
    IsConj (r (ZF.gal K ι z)) (r ((ZF.gal L κ (f z))⁻¹)) := by
  let φ := r.comp (ZF.gal K ι)
  let ψ := r.comp (ZF.gal L κ)
  let g := φ.prod (ψ.comp f)
  have h := horizonHits_frobs (K := K) (ι := ι)
    (degreeOne_le_cofinite ((one_class φ).and (one_class ψ)))
  have hz := h.range_subset_closure_image g (Set.mem_range_self z)
  rw [(isClosed_discrete _).closure_eq] at hz
  obtain ⟨u, hu, he⟩ := hz
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hu
  obtain ⟨⟨h1, h2⟩, hu⟩ := Set.mem_iUnion.mp hv
  rw [map_inv]
  change IsConj (g z).1 (g z).2⁻¹
  rw [← he]
  change IsConj (φ u) (ψ (f u))⁻¹
  obtain ⟨x, hx, y, hy, hxy⟩ := joint_lift K ι L κ v
  have h : φ x = ψ y := congrArg r hxy
  refine (h1 _ hu _ hx).trans ?_
  rw [h, ← map_inv]
  exact h2 _ hy _ (anti v u hu)

/-- A homomorphism cannot take the Frobenius slices pointwise to inverse slices. -/
private theorem no_reverse : ¬ ∀ v x, x ∈ frobs K ι v → (f x)⁻¹ ∈ frobs L κ v := by
  intro anti
  let φ := ZF.gal K ι
  let ψ := (ZF.gal L κ).comp f
  have hall z : IsConj (φ z)⁻¹ (ψ z) := by
    rw [← map_inv, show ψ z = (ψ z⁻¹)⁻¹ by simp]
    exact Conjugacy.isConj_global _ _ fun H =>
      inverse_finite f anti
        ⟨AlgEquiv.restrictNormalHom H, InfiniteGalois.restrictNormalHom_continuous H.1⟩ z⁻¹
  have surj : Function.Surjective φ := ZF.gal_surjective K ι
  obtain ⟨a, ha⟩ := Conjugacy.rigid_pm φ.toMonoidHom ψ.toMonoidHom surj
    (fun z => Or.inr (hall z))
  obtain ⟨σ, hσ⟩ := unreal F (AlgClosure F)
  obtain ⟨z, rfl⟩ := surj σ
  have h : IsConj (φ z) (ψ z) := isConj_iff.mpr ⟨a, (ha z).symm⟩
  exact hσ (h.trans (hall z).symm)

end

/-! ## Uniqueness -/

variable (f : ZF K ι ≃ₜ* ZF L κ)

private theorem integer_slope (v : FinPlace F)
    (h : ∀ z, z ∈ Nu.tags K ι v → f z ∈ Nu.tags L κ v) :
    ∃ m : ℤ, ∀ z, (f z).1.toAdd = z.1.toAdd * m := by
  obtain ⟨a, ha⟩ := slope (f : ZF K ι →ₜ* ZF L κ)
  obtain ⟨z, ht, hz⟩ := nonempty_frobs K ι v
  obtain ⟨m, hm⟩ := (nonempty_placeSlice L κ v _).mp ⟨f z, ha z, h z hz⟩
  dsimp only at hm
  rw [ht, zsmul_eq_mul, mul_comm] at hm
  have hc : (m : ℝ) = a := mul_left_cancel₀ (Place.finite_period_pos v).ne' hm
  exact ⟨m, fun x => by rw [hc]; exact ha x⟩

variable [StabProjection K] [StabProjection L] [PrimeDistribution K] [PrimeDistribution L]

public theorem time_of_tags
    (h : ∀ (v : FinPlace F) z, z ∈ Nu.tags K ι v ↔ f z ∈ Nu.tags L κ v)
    (z : ZF K ι) : (f z).1 = z.1 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinPlace F))
  obtain ⟨m, hm⟩ := integer_slope f v fun x => (h v x).mp
  obtain ⟨n, hn⟩ := integer_slope f.symm v fun y hy => (h v _).mpr (by simpa)
  have hmn := hn (f (.ofAdd 1, 1))
  rw [hm, f.symm_apply_apply] at hmn
  have hmn : m * n = 1 := by
    have : (m : ℝ) * n = 1 := by simpa using hmn.symm
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with rfl | rfl
  · exact Multiplicative.toAdd.injective (by simpa using hm z)
  · exfalso
    apply no_reverse (f : ZF K ι →ₜ* ZF L κ)
    rintro w x ⟨ht, hx⟩
    obtain ⟨y, hy, hfy⟩ := (h w x).mp hx
    refine ⟨?_, y, hy, inv_mem hfy⟩
    change ((f x)⁻¹).1.toAdd = _
    simp [hm, ht]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [HasContact L]

/-- The separate place measures, even just at finite places, determine time:
any topological group isomorphism matching them preserves it. -/
public theorem time (h : ∀ v : FinPlace F, (nu K ι v).map f = nu L κ v)
    (z : ZF K ι) : (f z).1 = z.1 :=
  time_of_tags f (fun v => tags f _ (h v)) z

/-!
## Naturality without given time

Supplement to `Nu.Natural`, by the same argument after recovering time.
-/

variable [FullLocal K] [NuLaw K] [FullLocal L] [NuLaw L]
  (h : ∀ v, (nu K ι v).map f = nu L κ v)
  (E : Param (ZF L κ))

include h

/-- Separate place measures determine full Euler data. -/
public theorem fullEuler : (E.comp (f : ZF K ι →ₜ* ZF L κ)).fullEuler = E.fullEuler := by
  rw [NuLaw.read, NuLaw.read, ← Nu.readEuler_map _ _ f (time f fun v => h v)]
  rw [funext h]

public theorem artin (v : FinPlace F) :
    ((E.comp f).comp (Prolong.std K ι v).locFin).artin =
      (E.comp (Prolong.std L κ v).locFin).artin := by
  rw [NuLaw.artin, NuLaw.artin, ← Nu.readArtin_map _ _ f (time f fun w => h w)]
  rw [funext h]

end OAI.NumberTheory.Langlands.FundamentalCurve.PulseCheck
