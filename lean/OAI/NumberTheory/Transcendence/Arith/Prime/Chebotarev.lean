module

public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
import OAI.NumberTheory.Transcendence.Arith.Prime.Density
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import OAI.NumberTheory.Transcendence.Arith.CFT.Dual
import OAI.NumberTheory.Transcendence.Arith.CFT.FrobMatch
import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Upper norm inequality and (topological) Chebotarev

Assembly steps:

* `CFT.UpperNorm` (assuming `Thesis.LTheory`). For the Hecke characters of
  the norm quotient, impose value 1.
  `PrimeDensity.orthogonality` computes the Dirichlet density. On the other hand
  the resulting set includes all primes below degree-one primes of L, giving
  the upper norm inequality.
* `Local.FrobeniusDensity` (assuming `Thesis.LTheory` and `CFT.Reciprocity`).
  This topological version of Chebotarev is an existence/density-of-elements
  statement, not an asymptotic. Reduce to an abelian extension with prescribed
  values of Galois characters on Frobenius elements of degree-one primes.
  Reciprocity converts this to prescribing values of Hecke characters, then
  the analytic existence argument applies.
-/

noncomputable section

open Filter Topology Set NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith
open PrimeDensity

/-! ### Upper bound on norm index -/

namespace CFT

/-- A mean can increase by at most the field degree if pulling back
a nonnegative function (or taking a minorant). -/
private lemma le_pullback {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {f : FinPlace K → ℂ} {g : FinPlace L → ℂ} {x y : ℂ}
    (hf : HasMean f x) (hg : HasMean g y) (hn : ∀ v, 0 ≤ (f v).re)
    (h : ∀ w, (g w).re ≤ (f (w.comap (algebraMap K L))).re) :
    y.re ≤ Module.finrank K L * x.re := by
  refine le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp hg.tendsto)
    (((Complex.continuous_re.tendsto _).comp hf.tendsto).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin,
    scale_tendsto.eventually (eventually_ge_atTop 0)] with s (hs : 1 < s) hscale
  dsimp
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re, ← mul_div_assoc,
    Complex.re_tsum (hg.summable hs), Complex.re_tsum (hf.summable hs)]
  apply div_le_div_of_nonneg_right _ hscale
  obtain ⟨sum, le⟩ := pullback_bound L (f := fun v => (f v * weight s v).re)
    (by
      intro v
      simpa [Complex.mul_re] using mul_nonneg (hn v) (weight_pos s v).le)
    ((hf.summable hs).map Complex.reCLM Complex.reCLM.continuous)
  refine le_trans (Summable.tsum_le_tsum ?_ ?_ sum) le
  · intro w
    let i := algebraMap K L
    let v := w.comap i
    change _ ≤ (_ * weight s v : ℂ).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul (h w) ?_ (weight_pos s w).le (hn _)
    rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl)]
    have hz := HeightOneSpectrum.one_lt_absNorm v
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (zero_lt_one.trans hz))
      (by exact_mod_cast Nat.le_self_pow (FinPlace.relF_pos i w).ne' _)
      (neg_nonpos.mpr (zero_lt_one.trans hs).le)
  · exact (hg.summable hs).map Complex.reCLM Complex.reCLM.continuous

public theorem UpperNorm.assemblyStep [Thesis.LTheory.{0}] : UpperNorm := by
  intro K L _ _ _ _ _ _ hopen
  let i := algebraMap K L
  let U := Idele.diag.range ⊔ (Idele.normMap i).range
  change U.index ≤ _
  have hd : Idele.diag.range ≤ U := le_sup_left
  have hu : IsOpen (U : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hopen
  have := Idele.finiteIndex hu hd

  -- Density of the primes where all characters take value 1.
  let A := Hecke.ann U
  have hcard : Nat.card A = U.index := Hecke.card_ann hu hd
  have hpos : 0 < U.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  have : Finite A := (Nat.card_pos_iff.mp (hcard.symm ▸ hpos)).2
  have hf := orthogonality A.subtype A.subtype_injective 1

  -- These include the contractions of all primes of absolute local degree one.
  have hg := (hasMean_one (K := L)).degreeOne (by simp)
  suffices (1 : ℝ) ≤ Module.finrank K L * (U.index : ℝ)⁻¹ by
    rw [← div_eq_mul_inv, one_le_div (by exact_mod_cast hpos)] at this
    exact_mod_cast this
  suffices (1 : ℂ).re ≤ Module.finrank K L * ((Nat.card A : ℂ)⁻¹).re by
    rwa [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.one_re] at this
  refine le_pullback hf hg (by intro; split <;> simp) ?_
  intro w
  by_cases hw : w.deg = 1
  swap
  · rw [ite_eq_right hw]; split <;> simp

  -- At local degree one every element is a norm.
  let v := w.comap i
  have hcv : (Place.fin w).comap i = Place.fin v := FinPlace.over rfl
  have hr : (Place.fin w).relDeg i = 1 :=
    Nat.eq_one_of_mul_eq_one_left ((Place.deg_eq hcv).symm.trans hw)
  have hm : varpi v ∈ U := by
    apply (show (Idele.normMap i).range ≤ U from le_sup_right)
    refine ⟨Idele.single _ (Place.mapUnits hcv v.uniformizer), ?_⟩
    rw [Idele.normMap_single hcv, Place.normMap_mapUnits, hr, pow_one]
    rfl
  rw [ite_eq_left hw, ite_eq_left]
  intro a
  exact Hecke.mem_ann.mp a.prop hm

end CFT


/-! ### Density of Frobenius elements -/

open CFT

namespace Local

variable [Thesis.LTheory.{0}] [Reciprocity]

/-- Abelian case: prescribe Frobenius in a finite abelian quotient of
the Galois group, using reciprocity + Dirichlet density. -/
private lemma exists_abelian {K : IntermediateField ℚ ℂ} [NumberField K]
    (σ : GK K) (U : Subgroup (GK K)) [U.Normal] [IsMulCommutative (GK K ⧸ U)]
    (hu : IsOpen (U : Set (GK K))) {P : Nat.Primes → Prop} (hP : ∀ᶠ p in cofinite, P p) :
    ∃ p, P p ∧ ∃ (ι : qbar →+* Qpbar p), localField K ι = ⊥ ∧ ∃ g,
      IsGeoFrobK K ι g ∧ σ⁻¹ * g ∈ U := by
  let A := Char.ann U
  have := QuotientGroup.discreteTopology_iff.mpr hu
  have : Finite (GK K ⧸ U) := finite_of_compact_of_discrete
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcard : Nat.card A ≠ 0 := by
    rw [Char.card_ann hu]
    exact Subgroup.FiniteIndex.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)).2

  -- The target is evaluation at σ⁻¹: reciprocity uses arithmetic Frobenius.
  let ψ : A →* Hecke K := heckeHom.comp A.subtype
  let t := (Char.eval σ⁻¹).comp A.subtype
  have hinj : Function.Injective ψ := GalChar.injective_hecke.comp A.subtype_injective
  have freq := ((orthogonality ψ hinj t).degreeOne
    (by intro; split <;> simp)).frequently (inv_ne_zero (by exact_mod_cast hcard))
  have hall : ∀ a : A, Match a.val (ψ a) := fun a => GalChar.match_hecke a.val
  unfold Match at hall

  by_contra no
  apply freq
  rw [eventually_finPlace]
  filter_upwards [hP, eventually_all.mpr hall] with p hp hm ι
  simp only [not_not]
  split_ifs with hd ht
  any_goals rfl
  -- At a prime inducing the target and satisfying the eventual conditions,
  -- take any Frobenius and check its image by characters.
  obtain ⟨g, hg⟩ := exists_geoFrobK K ι
  exfalso
  apply no
  refine ⟨p, hp, ι, (localField_eq_bot_iff ..).mpr hd, g, hg, ?_⟩
  by_contra hne
  obtain ⟨χ, hχ, hsep⟩ := Char.separates hu hne
  let a : A := ⟨χ, hχ⟩
  have eq : χ g⁻¹ = χ σ⁻¹ := (hm a ι g⁻¹ (by simpa using hg)
    _ (finPlace K ι).ord_uniformizer).trans (ht a)
  exact hsep (by rw [map_mul, ← eq, ← map_mul, inv_mul_cancel, map_one])

public theorem FrobeniusDensity.assemblyStep : FrobeniusDensity := by
  constructor
  intro K _ P hP σ
  apply mem_closure_iff_nhds.mpr
  intro W hW
  rw [nhds_subtype] at hW
  obtain ⟨s, hs, hsub⟩ := hW

  -- Choose a small enough normal neighborhood in GQ.
  have ht : Tendsto (fun x => (σ : GQ) * x) (𝓝 1) (𝓝 (σ : GQ)) := by
    have cont : Continuous (fun x => (σ : GQ) * x) := continuous_const.mul continuous_id'
    simpa using cont.tendsto 1
  obtain ⟨L, _, _, hk, hsmall⟩ := exists_galois_GK_subset K (ht hs)

  -- Cut down to the preimage of the cyclic group generated by σ
  -- modulo GK L; write the fixed field as F.
  let q := QuotientGroup.mk' (GK L)
  let C := Subgroup.zpowers (q σ)
  let H := GK K ⊓ C.comap q
  have σH : (σ : GQ) ∈ H := ⟨σ.prop, Subgroup.mem_zpowers _⟩
  have hopen : IsOpen (H : Set GQ) := by
    refine Subgroup.isOpen_mono (le_inf (GK_antitone hk) ?_) (isOpen_GK L)
    intro g hg
    have : q g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [Subgroup.mem_comap, this]
    exact C.one_mem
  obtain ⟨F, _, hF⟩ := exists_GK_eq H hopen
  have sub : GK F ≤ H := hF.le
  have subK : GK F ≤ GK K := sub.trans inf_le_left
  have kf : K ≤ F := (GK_le_iff ..).mp subK
  let σF : GK F := ⟨σ, hF.ge σH⟩

  -- The resulting quotient over F is abelian.
  let φ := q.comp (GK F).subtype
  have ker (x : GK F) : x ∈ φ.ker ↔ (x : GQ) ∈ GK L :=
    QuotientGroup.eq_one_iff _
  have ho : IsOpen (φ.ker : Set (GK F)) := by
    rw [show (φ.ker : Set (GK F)) = Subtype.val ⁻¹' (GK L : Set GQ) from Set.ext ker]
    exact (isOpen_GK L).preimage continuous_subtype_val
  have r : φ.range ≤ C := by
    rintro _ ⟨x, rfl⟩
    exact (sub x.prop).2
  have : IsCyclic (GK F ⧸ φ.ker) :=
    let e := QuotientGroup.quotientKerEquivRange φ
    isCyclic_of_injective ((Subgroup.inclusion r).comp e.toMonoidHom)
      ((Subgroup.inclusion_injective r).comp e.injective)
  obtain ⟨p, hp, ι, hι, g, hg, hmem⟩ := exists_abelian σF φ.ker ho hP

  -- Still degree one over K; thus still Frobenius.
  have hι' : localField K ι = ⊥ :=
    le_bot_iff.mp ((localField_monotone ι kf).trans hι.le)
  refine ⟨Subgroup.inclusion subK g, ?_, p, hp, ι, hι', ?_⟩
  · apply hsub
    change (g : GQ) ∈ s
    have hs' : (σ : GQ) * ((σ : GQ)⁻¹ * g) ∈ s :=
      hsmall ((ker _).mp hmem)
    rwa [mul_inv_cancel_left] at hs'
  · obtain ⟨t, ⟨tm, tf⟩, te⟩ := hg
    refine ⟨t, ⟨localGal_antitone ι kf tm, ?_⟩, te⟩
    simpa [resCard, hι, hι'] using tf

end Local

end OAI.NumberTheory.Transcendence.Arith
