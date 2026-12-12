module

public import OAI.NumberTheory.Transcendence.Arith.Local.Pointed
public import OAI.NumberTheory.Transcendence.Arith.Relative
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import OAI.NumberTheory.Transcendence.Arith.Local.GlobalPlace
import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob
import OAI.NumberTheory.Transcendence.Arith.Local.CpEmb

/-! # Summary: place and Galois conventions

Corroboration results to help check the finite place conventions in
particular in paper 1. Includes:
* GK/localGal are the actual absolute Galois groups
  of the subfield of ℂ / the completion formed via ι;
* every finite place (prime; normalization compatible with ℚₚ)
  arises; equality = SamePlace; similarly for places (normalized
  valuations) of the algebraic closure; extensions of embeddings,
  change of embeddings;
* decomposition, inertia, Frobenius (geometric; all lifts);
* residue cardinality, degree, unramifiedness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

/-- Claims for each embedding. -/
structure PlaceIdentification (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  place : (finPlace K ι).resPrime.val = p
  norm (x : K) : (finPlace K ι).abv x = ‖ι (inclQbar K x)‖
  equality (ι') : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι'
  orbit (ι') : SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι'
  completion : CompleteSpace (localField K ι) ∧ DenseRange (toLocal K ι) ∧
    ∀ x : K, (toLocal K ι x : Qpbar p) = ι (inclQbar K x)
  residue : resCard K ι = (finPlace K ι).asIdeal.absNorm ∧ resDeg K ι = (finPlace K ι).f
  degree : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).e * resDeg K ι
  degreeOne : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1
  unram : localField K ι ≤ Local.unram p ↔ (finPlace K ι).e = 1
  localGalois :
    IsAlgClosure (localField K ι) (Qpbar p) ∧
    ∃ e : localGal K ι ≃ₜ* Gal(Qpbar p/localField K ι), ∀ g x, e g x = (g : GQp p) x
  restriction : Topology.IsClosedEmbedding (resK K ι) ∧
    ∀ g x, ι ((resK K ι g : GQ) x) = (g : GQp p) (ι x)
  decomposition (σ : GK K) :
    σ ∈ decompAt K ι ↔ ∀ x, ‖ι ((σ : GQ) x)‖ = ‖ι x‖
  inertia (σ : GK K) :
    σ ∈ inertiaAt K ι ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x - x)‖ < 1
  frobenius (σ : GK K) :
    IsGeoFrobK K ι σ ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x ^ resCard K ι - x)‖ < 1
  exists_frobenius : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹
  frobenius_coset (σ : GK K) : IsGeoFrobK K ι σ →
    ∀ τ, IsGeoFrobK K ι τ ↔ σ⁻¹ * τ ∈ inertiaAt K ι

/-- Claims at each rational prime. -/
structure PlaceCoverageAt (p : ℕ) [Fact p.Prime] : Prop where
  closure (w : AbsoluteValue qbar ℝ) :
    (IsNonarchimedean w ∧ w p = (p : ℝ)⁻¹) ↔
    ∃ ι : qbar →+* Qpbar p, ∀ x, w x = ‖ι x‖
  cp (f : qbar →+* ℂ_[p]) :
    ∃ ι : qbar →+* Qpbar p, (algebraMap (Qpbar p) ℂ_[p]).comp ι = f
  extend (K : IntermediateField ℚ ℂ) [NumberField K] (i : K →+* Qpbar p) :
    ∃ ι : qbar →+* Qpbar p, ι.comp (inclQbar K).toRingHom = i
  finite (K : IntermediateField ℚ ℂ) [NumberField K] (v : FinPlace K) :
    v.resPrime.val = p → ∃ ι : qbar →+* Qpbar p, finPlace K ι = v
  abv (K : IntermediateField ℚ ℂ) [NumberField K] (w : AbsoluteValue K ℝ) :
    IsNonarchimedean w → w p = (p : ℝ)⁻¹ → ∃ v : PPlace K p, v.val.abv = w
  identify (K : IntermediateField ℚ ℂ) [NumberField K] (ι : qbar →+* Qpbar p) :
    PlaceIdentification K ι
  maxUnram (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F

structure PlaceCoverage : Prop where
  globalGalois (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] :
    letI := qbAlg K
    IsAlgClosure K qbar ∧
    ∃ e : GK K ≃ₜ* Gal(qbar/K), ∀ g x, e g x = (g : GQ) x
  place (p : ℕ) [Fact p.Prime] : PlaceCoverageAt p

-- In particular `decompAt` above is by definition the range of resK,
-- and inertiaAt is the image of local inertia.

variable (K : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-- Krull topology upgrade of a Galois group isomorphism given by identity. -/
private theorem gal {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A C] [Algebra B C]
    [Algebra.IsAlgebraic A C] [Algebra.IsAlgebraic B C] [IsAlgClosed C]
    {H : Subgroup Gal(C/A)}
    (e : H ≃* Gal(C/B)) (he : ∀ g x, e g x = (g : Gal(C/A)) x) :
    IsAlgClosure B C ∧ ∃ e : H ≃ₜ* Gal(C/B), ∀ g x, e g x = (g : Gal(C/A)) x := by
  refine ⟨⟨inferInstance,inferInstance⟩, ⟨e, ?_, ?_⟩, he⟩
  · change Continuous e
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [he]
      exact continuous_krull_iff.mp continuous_subtype_val x
        (Algebra.IsAlgebraic.isAlgebraic x) σ
  · change Continuous e.symm
    apply continuous_induced_rng.mpr
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [Function.comp_apply, ← he, e.apply_symm_apply]
      exact eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ

private theorem frob_iff (g : GQp p) (q : ℕ) :
    IsGeoFrob g q ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((resQ ι g) x ^ q - x)‖ < 1 := by
  simp only [map_sub, map_pow, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        (((isometry_algHom g.toAlgHom).continuous.pow q).sub continuous_id)

theorem placeIdentification [NumberField K] : PlaceIdentification K ι where
  place := resPrime_finPlace ..
  norm := abv_finPlace K ι
  equality _ := finPlace_eq_iff ..
  orbit _ := samePlace_iff_orbit
  completion := ⟨inferInstance,denseRange_toLocal K ι,coe_toLocal K ι⟩
  residue := ⟨resCard_eq_absNorm ..,resDeg_eq_f ..⟩
  degree := finrank_localField_eq ..
  degreeOne := localField_eq_bot_iff ..
  unram := by rw [localField_le_unram, inertia_le_localGal_iff]
  localGalois := by
    rw [← fixingSubgroup_localField]
    exact gal (fixingSubgroupEquiv _) (fun _ _ => rfl)
  restriction := ⟨isClosedEmbedding_resK .., fun _ _ => resQ_apply ..⟩
  decomposition := mem_range_resK K ι
  inertia σ := by
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,(mem_inertia_iff_global ι g).mp hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,(mem_inertia_iff_global ι g).mpr h,rfl⟩
  frobenius σ := by
    rw [isGeoFrobK_iff]
    simp_rw [frob_iff ι]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,h,rfl⟩
  exists_frobenius := arithFrobAt_spec ..
  frobenius_coset _ h := h.iff_inv_mul_mem

theorem placeCoverage : PlaceCoverage where
  globalGalois K h := by
    let := qbAlg K
    have := qbAlg_alg (K := K)
    exact gal (GKEquiv K) fun _ _ => rfl
  place p hp := {
    closure w := by
      constructor
      · rintro ⟨hn,hw⟩; exact exists_emb_abv hn hw
      · rintro ⟨ι,h⟩
        obtain ⟨w',hna,hw,e⟩ := exists_abv_of_emb ι
        have : w = w' := DFunLike.ext _ _ fun x => (h x).trans (e x).symm
        exact this.symm ▸ And.intro hna hw
    cp := exists_qpbar_comp
    extend K _ := emb_surjective p K
    finite K _ v hv := by
      obtain ⟨ι,h⟩ := pPlace_surjective K p ⟨v,hv⟩
      exact ⟨ι,congrArg Subtype.val h⟩
    abv _ _ _ hw := PPlace.exists_abv_eq hw Fact.out
    identify K _ ι := placeIdentification K ι
    maxUnram _ _ := le_unram_iff_finrank_res
  }

end OAI.NumberTheory.Transcendence.Arith.Local
