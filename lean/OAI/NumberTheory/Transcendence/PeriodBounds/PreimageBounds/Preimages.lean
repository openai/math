module

public import OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.Cost
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtale
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleLocalization
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds

open MahlerSampling ReturnBounds
open scoped TensorProduct

section Bridge

open Module PrimeSpectrum Localization

open AlgebraicGeometry CategoryTheory Limits in
lemma ff_open (S U : Type) [CommRing S] [CommRing U] [Nontrivial U]
    [Algebra S U] [Algebra.Etale S U] :
    ∃ s : S, s ≠ 0 ∧
      ∀ (L : Type) [CommRing L] [Algebra S L],
      IsUnit (algebraMap S L s) → Module.FaithfullyFlat L (L ⊗[S] U) := by
  have hopen : IsOpenMap (comap (algebraMap S U)) :=
    isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  obtain ⟨p, hp⟩ := Set.range_nonempty (comap (algebraMap S U))
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hps, hs⟩ :=
    isBasis_basic_opens.exists_subset_of_mem_open hp hopen.isOpen_range
  refine ⟨s, fun e => hps (e ▸ p.asIdeal.zero_mem), ?_⟩
  intro L _ _ hu
  apply Module.FaithfullyFlat.of_comap_surjective
  intro q
  have hq : comap (algebraMap S L) q ∈ Set.range (comap (algebraMap S U)) :=
    hs (Ideal.notMem_of_isUnit q.asIdeal hu)
  obtain ⟨z, hz⟩ : q ∈ Set.range (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap S L)))
      (Spec.map (CommRingCat.ofHom (algebraMap S U)))) := by
    rw [Scheme.Pullback.range_fst]
    exact hq
  rw [← pullbackSpecIso_hom_fst', Scheme.Hom.comp_apply] at hz
  exact ⟨_, hz⟩

/-- Given A → S → U, with S clean generically and U étale over S,
specialize A to a number field K. To force both fibers irreducible
it suffices to ask this for a single étale test V plus avoidance.
Then the intermediate fiber is a field L, itself making the
specialization over S irreducible.

Indeed one can assume V = U shrunk over A so that étale over A,
with the intermediate S shrunk so that specialization downstairs
is detected (faithful flatness). Concretely we use `Clean`
and avoidance on K.
Irreducibility expressed by domain conditions. -/
lemma orbit_test (A S U : Type) [CommRing A] [CommRing S] [CommRing U]
    [IsDomain A] [IsDomain S] [IsDomain U]
    [Algebra A S] [Algebra S U] [Algebra.Etale S U]
    [FaithfulSMul A S] [Algebra.IsAlgebraic A S]
    {d : A} (hd : d ≠ 0) (clean : Clean d S) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra A V) (_ : Algebra.Etale A V)
      (_ : IsDomain V) (a : A), a ≠ 0 ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra A K],
        algebraMap A K a ≠ 0 → IsDomain (K ⊗[A] V) →
        ∃ (L : Type) (_ : Field L) (_ : NumberField L)
          (_ : Algebra A L) (_ : Algebra K L) (_ : Algebra S L)
          (_ : IsScalarTower A K L) (_ : IsScalarTower A S L),
          Algebra.IsPushout A K S L ∧ finrank K L = finrank A S ∧
            IsDomain (L ⊗[S] U) := by
  let := Algebra.compHom U (algebraMap A S)
  have : IsScalarTower A S U := .of_algebraMap_eq' rfl
  have := FaithfulSMul.trans A S U
  obtain ⟨s, hs, ff⟩ := ff_open S U
  obtain ⟨a, ha, dvd⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := A) s).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hs)
  refine ⟨Away d ⊗[A] U, inferInstance, inferInstance, ?_,
    domain_away ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).mpr hd), a, ha, ?_⟩
  · have := clean.etale
    let : Algebra S (Away d ⊗[A] S) := Algebra.TensorProduct.rightAlgebra
    let e := Algebra.IsPushout.cancelBaseChangeAlg A (Away d) S (Away d ⊗[A] S) U
    have := Algebra.Etale.comp A (Away d ⊗[A] S) ((Away d ⊗[A] S) ⊗[S] U)
    exact .of_equiv (e.restrictScalars A)
  intro K _ _ _ haK hdom
  obtain ⟨unit, dom⟩ := domain_base hdom
  let L := K ⊗[A] S
  let : Algebra S L := Algebra.TensorProduct.rightAlgebra
  have good : IsDomain (L ⊗[S] U) :=
    (Algebra.IsPushout.cancelBaseChangeAlg A K S L U).injective.isDomain _
  have faithful := ff L (isUnit_of_dvd_unit (map_dvd (algebraMap S L) dvd) (by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K L]
    exact (isUnit_iff_ne_zero.mpr haK).map _))
  have domL : IsDomain L :=
    (FaithfulSMul.algebraMap_injective L (L ⊗[S] U)).isDomain _
  have := (clean.baseChange unit).1
  let : Field L := (IsField.of_isDomain_of_finite K L).toField
  exact ⟨L, _, NumberField.of_module_finite K L, _, _, _, _, _,
    inferInstance, clean.degree unit, good⟩

end Bridge

open MvPolynomial

variable {ι : Type}

local notation "A" => MvPolynomial ι ℚ

/-- Specialization is good for the test T. -/
@[expose] public def Good (T : Type) [CommRing T] [Algebra A T]
    {L : Type} [Field L] [CharZero L] (x : ι → L) : Prop :=
  letI := (aeval (R := ℚ) x).toAlgebra
  IsDomain (L ⊗[A] T)

/-- Pointwise specification of the principal open in the source of t.
Packaged to separate use of A on the source and target. -/
structure Source (t : MapConcentration.Tree ι) {S : Type} [CommRing S] (x : ι → S) : Prop where
  unit : IsUnit (aeval x (t.f none))
  lift {F : Type} [Field F] [CharZero F] (z : ι → F)
    (h : IsUnit (aeval z (t.f none))) : ∃ τ : S →+* F, τ ∘ x = z
  ext {F : Type} [Field F] (τ σ : S →+* F) : τ ∘ x = σ ∘ x → τ = σ
  pull (T : Type) [CommRing T] [Algebra A T] [IsDomain T] [Algebra.Etale A T] :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra S U)
      (_ : Algebra.Etale S U) (_ : IsDomain U),
      ∀ (L : Type) [Field L] [CharZero L] [Algebra S L],
        IsDomain (L ⊗[S] U) → Good T (algebraMap S L ∘ x)

lemma hom_ext {S : Type} [CommRing S] {f g : A →+* S}
    (h : ∀ i, f (X i) = g (X i)) : f = g :=
  MvPolynomial.ringHom_ext (RingHom.congr_fun (Subsingleton.elim (f.comp C) (g.comp C))) h

lemma source_exists [Finite ι] (t : MapConcentration.Tree ι)
    (h : (t.f none).map (algebraMap ℤ ℚ) ≠ 0) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra ℚ S)
      (_ : Algebra.FiniteType ℚ S) (x : ι → S),
      Source t x ∧ Algebra.trdeg ℚ A = Algebra.trdeg ℚ S := by
  let d := (t.f none).map (algebraMap ℤ ℚ)
  let S := Localization.Away d
  let x := algebraMap A S ∘ X
  have nz : Submonoid.powers d ≤ nonZeroDivisors A :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero h)
  have : IsDomain S := IsLocalization.isDomain_localization nz
  have : Algebra.FiniteType ℚ S := .trans (S := A) inferInstance inferInstance
  have := IsLocalization.isAlgebraic S (Submonoid.powers d)
  have := (faithfulSMul_iff_algebraMap_injective A S).mpr (IsLocalization.injective _ nz)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, x,
    ⟨?_, ?_, ?_, ?_⟩, by rw [← trdeg_add_eq ℚ A («A» := S), trdeg_eq_zero (R := A), add_zero]⟩
  · have e : (aeval x).toRingHom = algebraMap A S := hom_ext (by intro i; simp [x])
    let := Ring.toIntAlgebra S
    rw [← aeval_map_algebraMap ℚ]
    change IsUnit ((aeval x).toRingHom d)
    rw [e]
    exact IsLocalization.Away.algebraMap_isUnit d
  · intro F _ _ z hz
    have hu : IsUnit ((aeval z).toRingHom d) := by
      rw [← aeval_map_algebraMap ℚ] at hz
      exact hz
    exact ⟨_, funext fun i => (IsLocalization.Away.lift_eq d hu _).trans (aeval_X ..)⟩
  · intro F _ σ τ eq
    exact IsLocalization.ringHom_ext (Submonoid.powers d) (hom_ext (congrFun eq))
  · intro T _ _ _ _
    refine ⟨S ⊗[A] T, inferInstance, inferInstance, inferInstance,
      domain_away ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A T)).mpr h), ?_⟩
    intro L _ _ _ dom
    let := (aeval (R := ℚ) (algebraMap S L ∘ x)).toAlgebra
    have : IsScalarTower A S L := .of_algebraMap_eq' <| hom_ext (aeval_X _)
    exact (Algebra.TensorProduct.cancelBaseChange A S L L T).symm.injective.isDomain _

lemma Graph.right_unique {R : Type} [CommRing R] {t : MapConcentration.Tree ι}
    {x y z : ι → R} (h : Graph t x y) (g : Graph t x z) : y = z :=
  funext fun i => h.1.mul_right_cancel ((h.2 i).symm.trans (g.2 i))

variable {t : MapConcentration.Tree ι}

/-- Dominance (hits imply detection), then algebraicity by transcendence
degree. `S` represents the principal open in the source; no shrinking yet. -/
lemma dominant [Finite ι] {k : Type} [NontriviallyNormedField k] [CharZero k]
    (hits : ∀ y : ι → k, (∀ i, ‖y i‖ ≤ 2) → ∃ z, Graph t z y) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra A S)
      (_ : FaithfulSMul A S) (_ : Algebra.IsAlgebraic A S)
      (_ : Algebra.FiniteType A S) (x : ι → S),
      Source t x ∧ Graph t x (algebraMap A S ∘ X) := by
  obtain ⟨S, _, _, _, ft, x, src, dim⟩ := source_exists t (by
    obtain ⟨z, hz⟩ := hits 0 (by simp)
    have h := hz.1.ne_zero
    rw [← aeval_map_algebraMap ℚ] at h
    exact ne_zero_of_map h)
  choose u hu using fun i => src.unit.dvd (a := aeval x (t.f (some i)))
  let := (aeval (R := ℚ) u).toAlgebra
  have graph : Graph t x (algebraMap A S ∘ X) := by
    refine ⟨src.unit, fun i => ?_⟩
    change _ = (aeval (R := ℚ) u (X i)) * _
    rw [aeval_X, hu, mul_comm]
  have faithful : FaithfulSMul A S := by
    rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro p hp
    -- Adapting OAI.NumberTheory.Transcendence.IteratedPeriods.Nash.Branch uniqueness.
    apply map_injective _ (algebraMap ℚ k).injective
    refine MvPolynomial.funext_set (fun _ => Metric.closedBall (0 : k) 2)
      (fun _ => infinite_of_mem_nhds _ (Metric.closedBall_mem_nhds _ (by norm_num))) fun y hy => ?_
    obtain ⟨z, hz⟩ := hits y fun i => by simpa using hy i (Set.mem_univ _)
    obtain ⟨σ, rfl⟩ := src.lift z hz.1
    have e : σ.comp (algebraMap A S) = (aeval y).toRingHom :=
      hom_ext fun i => (congrFun ((graph.map σ).right_unique hz) i).trans (aeval_X ..).symm
    rw [map_zero, map_zero, eval_map]
    exact (RingHom.congr_fun e.symm p).trans (by rw [RingHom.comp_apply, hp, map_zero])
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℚ A S
  refine ⟨S, inferInstance, inferInstance, inferInstance, faithful, ?_, this, x, src, graph⟩
  rw [← trdeg_eq_zero_iff, ← Cardinal.add_right_inj_of_lt_aleph0
    (trdeg_lt_aleph0_of_finiteType (R := ℚ) (S := A)), add_comm, trdeg_add_eq, zero_add]
  exact dim.symm

/-- The geometric and arithmetic output of a specialization. `x`
separates K-embeddings and each geometric point above any conjugate
of y is a conjugate of x above that embedding of K. -/
public structure Drawn (t : MapConcentration.Tree ι)
    {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (x : ι → L) (y : ι → K) : Prop where
  integral (i : ι) : IsIntegral ℤ (y i)
  small (σ : K →+* ℂ) (i : ι) : ‖σ (y i)‖ ≤ 2
  graph : Graph t x (algebraMap K L ∘ y)
  sep (F : Type) [Field F] [Algebra K F] :
    Function.Injective fun τ : L →ₐ[K] F => τ ∘ x
  lift {F : Type} [Field F] [CharZero F] (σ : K →+* F)
    (z : ι → F) : Graph t z (σ ∘ y) →
    ∃ τ : L →+* F, τ.comp (algebraMap K L) = σ ∧ τ ∘ x = z

/-- Draw an entire Hilbert fiber of the generic degree.
Crucially that degree is independent of T. -/
public theorem draw [GenericEtale] (sam : EtaleSamplingExists)
    [Finite ι] {k : Type} [NontriviallyNormedField k] [CharZero k]
    (hits : ∀ y : ι → k, (∀ i, ‖y i‖ ≤ 2) → ∃ z, Graph t z y) :
    ∃ e : ℕ, ∀ (T : Type) [CommRing T] [Algebra A T] [IsDomain T] [Algebra.Etale A T]
      (g : A), g ≠ 0 →
      ∃ (K L : Type) (_ : Field K) (_ : NumberField K)
        (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (x : ι → L) (y : ι → K),
        Drawn t x y ∧ Module.finrank K L = e ∧ aeval y g ≠ 0 ∧ Good T x := by
  obtain ⟨S, _, _, _, _, _, _, x, src, graph⟩ := dominant hits
  obtain ⟨d, hd, clean⟩ := GenericEtale.exists_finite_etale A S
  refine ⟨Module.finrank A S, ?_⟩
  intro T _ _ _ _ g hg
  obtain ⟨U, _, _, _, _, pull⟩ := src.pull T
  obtain ⟨V, _, _, _, _, a, ha, test⟩ := orbit_test A S U hd clean
  obtain ⟨_, samp⟩ := sam ι V
  have := samp.neBot
  obtain ⟨y, ⟨⟨int, small⟩, dom⟩, avo, ne⟩ :=
    (((samp.integral.and samp.small).and samp.domain).and
      ((samp.dense ha).and (samp.dense hg))).exists
  let := y.ev.toAlgebra
  have yi i : algebraMap A y.K (X i) = y.x i := aeval_X ..
  obtain ⟨L, _, _, _, _, _, _, _, sq, degree, good⟩ := test y.K avo dom
  refine ⟨y.K, L, _, inferInstance, _, inferInstance, _, algebraMap S L ∘ x, y.x,
    ⟨int, small, ?_, ?_, ?_⟩, degree, ne, pull L good⟩
  · have e : algebraMap y.K L ∘ y.x = algebraMap S L ∘ (algebraMap A S ∘ X) := by
      funext i
      simp only [Function.comp_apply, ← yi, ← IsScalarTower.algebraMap_apply]
    exact e.symm ▸ graph.map _
  · intro F _ _ τ υ eq
    have : τ.toRingHom = υ.toRingHom := sq.ringHom_ext
      (τ.comp_algebraMap.trans υ.comp_algebraMap.symm)
      (src.ext _ _ eq)
    exact AlgHom.ext (RingHom.congr_fun this)
  · intro F _ _ σ z hz
    obtain ⟨φ, rfl⟩ := src.lift z hz.1
    have comm : σ.comp (algebraMap A y.K) = φ.comp (algebraMap A S) :=
      hom_ext fun i => (congrArg σ (yi i)).trans (congrFun (hz.right_unique (graph.map φ)) i)
    obtain ⟨τ, eq, eq'⟩ := sq.exists_ringHom comm
    exact ⟨τ, eq, funext fun i => RingHom.congr_fun eq' _⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds
