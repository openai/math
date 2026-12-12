module

public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization


/-!
# Dimension and altitude for affine domains over fields

Through `affineDomain_point_height` is a modified port (extract,
module system, namespace/import changes) of
`OAI/Computability/BorderVNP/BranchCurveAffineDimension.lean`
in OpenAI's November release; Apache License 2.0 (see LICENSE).
-/

public section

namespace OAI.NumberTheory.Transcendence.AffineDimension

/-- Every closed point of affine space in dimension `n` has height `n`. -/
theorem affineSpace_point_height {K : Type*} [Field K] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top' (I := m))
    simpa using h
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let Q := m.map e
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := Q.under (MvPolynomial (Fin n) K)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have hm : Q.height = m.height := e.height_map m
    rw [← hm, Polynomial.height_eq_height_add_one p Q, ih p, Nat.cast_succ]

/-- An integral Noether normalization gives both the dimension and the
height of each closed point of the affine domain. -/
theorem dimension_of_normalization {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal]
    (n : ℕ) (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (hinj : Function.Injective g) (hint : g.toRingHom.IsIntegral) :
    (m.height : WithBot ℕ∞) = ringKrullDim A ∧ ringKrullDim A = n := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let R := MvPolynomial (Fin n) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin n) K))
  let p := m.under R
  have : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal m
  have hheight : (n : ℕ∞) ≤ m.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p m, affineSpace_point_height n p]
    exact le_self_add
  have hdim : ringKrullDim A ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    intro P Q hPQ
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal) (J := Q.asIdeal) hPQ
  have hR : ringKrullDim R = n := by simp [R]
  rw [hR] at hdim
  have low : (n : WithBot ℕ∞) ≤ m.height := by exact_mod_cast hheight
  have high : (m.height : WithBot ℕ∞) ≤ ringKrullDim A :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  exact ⟨le_antisymm high (hdim.trans low), le_antisymm hdim (low.trans high)⟩

/-- Closed points of an affine domain all have the full Krull dimension.
Noether normalization gives a finite polynomial subring; going down lifts
the full chain at the contracted closed point. -/
theorem affineDomain_point_height {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  exact (dimension_of_normalization m n g hinj hint).1

end OAI.NumberTheory.Transcendence.AffineDimension

/-- Krull dimension via transcendence degree. -/
theorem Algebra.FiniteType.ringKrullDim_eq_trdeg
    (k A : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim A = (Algebra.trdeg k A).toENat := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  rw [(OAI.NumberTheory.Transcendence.AffineDimension.dimension_of_normalization m n g hinj hint).2]
  let R := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have e := lift_trdeg_add_eq k R A
  rw [trdeg_eq_zero (R := R), MvPolynomial.trdeg_of_isDomain] at e
  have h := congrArg Cardinal.toENat e
  simp at h
  simp [← h]

private theorem isolated_maximal {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsJacobsonRing A] {J p : Ideal A}
    (h : p ∈ J.minimalPrimes) :
    ∃ m : Ideal A, m.IsMaximal ∧ p ≤ m ∧
      ∀ q : Ideal A, q.IsPrime → J ≤ q → q ≤ m → p ≤ q := by
  have hf := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).sdiff (t := {p})
  let I := hf.toFinset.prod id
  have hIp : ¬ I ≤ p.jacobson := by
    rw [IsJacobsonRing.out' _ h.1.1.isRadical]
    intro hle
    obtain ⟨q,hq,hqp⟩ := h.1.1.prod_le.mp hle
    rw [hf.mem_toFinset] at hq
    exact hq.2 (le_antisymm hqp (h.2 hq.1.1 hqp))
  rw [Ideal.jacobson, le_sInf_iff] at hIp
  push Not at hIp
  obtain ⟨m, ⟨hpm,hm⟩, hIm⟩ := hIp
  refine ⟨m, hm, hpm, fun q hq hJq hqm => ?_⟩
  obtain ⟨p',hp',hle⟩ := Ideal.exists_minimalPrimes_le hJq
  by_cases eq : p' = p
  · exact eq ▸ hle
  · exact (hIm (hm.isPrime.prod_le.mpr
      ⟨p', hf.mem_toFinset.mpr ⟨hp',eq⟩, hle.trans hqm⟩)).elim

/-- Altitude via isolated specialization to a maximal ideal. -/
theorem PrimeSpectrum.height_add_coheight_eq_of_jacobson
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (he : ∀ m : Ideal A, m.IsMaximal → (m.height : WithBot ℕ∞) = ringKrullDim A)
    (p : PrimeSpectrum A) :
    ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) = ringKrullDim A := by
  apply le_antisymm
  · have : Nonempty (PrimeSpectrum A) := ⟨p⟩
    rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, WithBot.coe_le_coe]
    exact le_iSup (fun q : PrimeSpectrum A => Order.height q + Order.coheight q) p
  obtain ⟨s,hp,hs⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing p.asIdeal
  let J := Ideal.span (s : Set A)
  obtain ⟨m,hm,hpm,iso⟩ := isolated_maximal hp
  rw [← he m hm, WithBot.coe_le_coe, add_comm]
  have hJm : J ≤ m := hp.le.trans hpm
  let q := Ideal.Quotient.mk J
  let z : PrimeSpectrum (A ⧸ J) := ⟨m.map q, Ideal.isPrime_map_quotientMk_of_isPrime hJm⟩
  have hd : m.height ≤ Order.height z + Order.height p := by
    rw [← z.height_eq_orderHeight, ← p.height_eq_orderHeight, ← hs]
    simpa using Ideal.height_le_height_add_encard_of_subset (p := m)
      (s : Set A) (Ideal.span_le.mp hJm)
  refine hd.trans (add_le_add_left ?_ _)
  rw [← WithBot.coe_le_coe, Order.height_eq_krullDim_Iic, Order.coheight_eq_krullDim_Ici]
  have hz : Ideal.comap q z.asIdeal = m := by
    rw [show z.asIdeal = _ from rfl, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    apply sup_eq_left.mpr
    exact fun x hx => hJm (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  let φ (w : Set.Iic z) : Set.Ici p :=
    ⟨comap q w, by
      refine iso _ (comap q w).isPrime ?_ ?_
      · intro x hx
        change q x ∈ w.val.asIdeal
        rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact Ideal.zero_mem _
      · exact le_trans (Ideal.comap_mono w.property) hz.le⟩
  apply Order.krullDim_le_of_strictMono φ
  intro w w' hw
  change Ideal.comap q _ < Ideal.comap q _
  simp only [lt_iff_le_not_ge, Ideal.comap_le_comap_iff_of_surjective q
    Ideal.Quotient.mk_surjective]
  exact lt_iff_le_not_ge.mp hw

theorem Algebra.FiniteType.height_add_coheight_eq
    (k : Type*) [Field k] {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A]
    (p : PrimeSpectrum A) :
    ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) = ringKrullDim A :=
  have := Algebra.FiniteType.isNoetherianRing k A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  PrimeSpectrum.height_add_coheight_eq_of_jacobson
    (fun m _ => OAI.NumberTheory.Transcendence.AffineDimension.affineDomain_point_height (K := k) m) p

lemma Algebra.FiniteType.ringKrullDim_lt_top
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [h : Algebra.FiniteType k A] :
    ringKrullDim A < ⊤ := by
  obtain ⟨n,f,hf⟩ := iff_quotient_mvPolynomial''.mp h
  refine lt_of_le_of_lt (ringKrullDim_le_of_surjective f.toRingHom hf) ?_
  simp
  exact WithBot.coe_lt_coe.mpr (show (n : ℕ∞) < ⊤ by simp)
