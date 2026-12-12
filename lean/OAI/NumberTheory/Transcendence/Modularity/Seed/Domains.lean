module

public import OAI.NumberTheory.Transcendence.Modularity.Seed.Types
import OAI.NumberTheory.Transcendence.Modularity.Seed.RankOne
import OAI.NumberTheory.Transcendence.Modularity.CNL.BaseChangePS
import OAI.NumberTheory.Transcendence.Modularity.CNL.DerivPS
import OAI.NumberTheory.Transcendence.Modularity.CNL.Regular
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Absolute domains for local types

We check geometric integrality for the rank-one parameter ring.
In a power series ring over the coefficient DVR, with coordinates
centered in a fixed residue disk, consider
`c * (x₀*y₀ + x₁*y₁) - w`, with w a nonzero constant.

For example if x can be specialized to zero: after this specialization
any nonunit factor is divisible by a uniformizer, but the derivative
in x₀ specializes to c*y₀, nonzero even on reduction. This precludes
reducibility. The case of c specializing to zero is similar.
Otherwise we're smooth.

This lets us finish the chart argument, tabled as `Domains`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open IsLocalRing CNL

namespace RankOne

open MvPowerSeries Atlas
open scoped MvPowerSeries.WithPiTopology

variable {σ O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

section DVR

local notation "PS" => MvPowerSeries σ O

variable {π : O}

lemma primitive_coeff (hπ : Irreducible π) {f : PS} (h : ¬ C π ∣ f) :
    ∃ d, IsUnit (coeff d f) := by
  by_contra! hn
  have hdiv d : π ∣ coeff d f := by
    rw [← Ideal.mem_span_singleton,
      ← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
    exact hn d
  choose x hx using hdiv
  apply h
  refine ⟨x, ?_⟩
  ext d
  erw [coeff_C_mul]
  exact hx d

omit [IsDomain O] [IsDiscreteValuationRing O] in
lemma deriv_C (d : Derivation O PS PS) (x : O) : d (C x) = 0 := by
  rw [← algebraMap_ps_apply, d.map_algebraMap]

omit [IsDomain O] [IsDiscreteValuationRing O] in
lemma deriv_dvd (d : Derivation O PS PS) {f : PS} (h : C π ∣ f) :
    C π ∣ d f := by
  obtain ⟨g, rfl⟩ := h
  rw [d.leibniz, deriv_C, smul_zero, add_zero, smul_eq_mul]
  exact dvd_mul_right _ _

variable [Finite σ]

lemma prime_of_irred {f : PS} (h : Irreducible f) : Prime f :=
  letI := mvPowerSeries_regular σ O
  letI := IsRegularLocalRing.uniqueFactorizationMonoid PS
  h.prime

lemma prime_pi (hπ : Irreducible π) : Prime (C π : PS) := by
  apply prime_of_irred
  constructor
  · rw [isUnit_iff_constantCoeff, constantCoeff_C]
    exact hπ.not_isUnit
  intro a b h
  rw [isUnit_iff_constantCoeff, isUnit_iff_constantCoeff]
  exact hπ.isUnit_or_isUnit (by rw [← map_mul, ← h, constantCoeff_C])

lemma pi_not_dvd_unit (hπ : Irreducible π) {f : PS} (hf : IsUnit f) :
    ¬ C π ∣ f := by
  rintro ⟨g,rfl⟩
  exact (prime_pi hπ).not_isUnit (isUnit_of_mul_isUnit_left hf)

lemma pi_dvd_factor (hπ : Irreducible π) {w : O} (hw : w ≠ 0)
    {f : PS} (hf : f ∣ C w) (hn : ¬ IsUnit f) :
    C π ∣ f := by
  obtain ⟨n,h⟩ := IsDiscreteValuationRing.associated_pow_irreducible hw hπ
  obtain ⟨i,-,hi⟩ := (dvd_prime_pow (prime_pi hπ) n).mp (hf.trans
    (by rw [← map_pow]; exact map_dvd _ h.dvd))
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hi
    exact hn (isUnit_iff_dvd_one.mpr hi.dvd)
  exact (dvd_pow_self _ hi0).trans hi.symm.dvd

lemma smooth (hπ : Irreducible π) (d : Derivation O PS PS) {f : PS}
    (hf : f ∈ maximalIdeal PS) (hd : IsUnit (d f)) :
    (∃ i, IsUnit (coeff i f)) ∧ Prime f := by
  refine ⟨primitive_coeff hπ (mt (deriv_dvd d) (pi_not_dvd_unit hπ hd)),
    prime_of_irred ⟨hf, ?_⟩⟩
  rintro a b rfl
  rw [d.leibniz, smul_eq_mul, smul_eq_mul] at hd
  by_contra! hn
  exact (maximalIdeal PS).add_mem ((maximalIdeal PS).mul_mem_right _ hn.1)
    ((maximalIdeal PS).mul_mem_right _ hn.2) hd

/-- If a specialization to a nonzero constant has a first-order
variation even after reduction, we have an irreducible equation. -/
lemma singular [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    (hπ : Irreducible π) (d : Derivation O PS PS) (e : PS →ₐ[O] PS) {f : PS}
    (hf : f ∈ maximalIdeal PS)
    {w : O} (hw : w ≠ 0) (he : e f = C w) (hd : ¬ C π ∣ e (d f)) :
    (∃ i, IsUnit (coeff i f)) ∧ Prime f := by
  refine ⟨primitive_coeff hπ (fun h ↦ hd ?_), prime_of_irred ⟨hf, ?_⟩⟩
  · have := map_dvd e (deriv_dvd d h)
    rwa [← algebraMap_ps_apply, e.commutes, algebraMap_ps_apply] at this
  · rintro a b rfl
    by_contra! hn
    rw [map_mul] at he
    apply hd
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    exact dvd_add
      (dvd_mul_of_dvd_left (pi_dvd_factor hπ hw ⟨_,he.symm⟩ (CNL.map_mem e hn.1)) _)
      (dvd_mul_of_dvd_left (pi_dvd_factor hπ hw ⟨_,he.symm.trans (mul_comm ..)⟩
        (CNL.map_mem e hn.2)) _)

end DVR

local notation "PS" => MvPowerSeries Var O

variable [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]

lemma coord_deriv (center : Var → O) (i : Var) :
    ∃ d : Derivation O PS PS, ∀ j, d (coords center j) = if j = i then 1 else 0 := by
  obtain ⟨d,h⟩ := exists_derivation_ps (O := O) (fun j ↦ if j = i then 1 else 0)
  exact ⟨d, fun j ↦ by rw [coords, map_add, deriv_C, zero_add, h]⟩

lemma coord_specialize (center : Var → O) (cond : Var → Bool)
    (h : ∀ i, cond i = true → coords center i ∈ maximalIdeal PS) :
    ∃ e : PS →ₐ[O] PS,
      ∀ i, e (coords center i) = if cond i then 0 else coords center i := by
  let x (i : Var) : PS := X i - (if cond i then coords center i else 0)
  have hx i : x i ∈ maximalIdeal PS := by
    refine (maximalIdeal PS).sub_mem (X_mem i) ?_
    split
    · exact h i ‹_›
    · exact Ideal.zero_mem _
  obtain ⟨e, -, he⟩ := exists_evalPS (Algebra.ofId O PS) x hx
  refine ⟨e, fun i ↦ ?_⟩
  rw [coords, map_add, ← algebraMap_ps_apply, e.commutes, algebraMap_ps_apply, he]
  unfold x
  rw [← add_sub_assoc, ← coords]
  split
  · exact sub_self _
  · exact sub_zero _

lemma relation_prime (center : Var → O) {w : O} (hw : w ≠ 0)
    (hf : weight (coords center) - C w ∈ maximalIdeal PS) :
    (∃ i, IsUnit (coeff i (weight (coords center) - C w))) ∧
    Prime (weight (coords center) - C w) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let z := coords center
  let a := z (.x 0) * z (.y 0) + z (.x 1) * z (.y 1)
  let f := weight z - C w
  have eqn : f = z .c * a - C w := by simp [f, weight, dotProduct, a, xvec, yvec]
  choose d hd using coord_deriv center
  change ∀ i j, (d i) (z j) = _ at hd
  have nz i : ¬ C π ∣ z i := by
    intro h
    have h' := deriv_dvd (d i) h
    rw [hd, ite_eq_left rfl] at h'
    exact pi_not_dvd_unit hπ isUnit_one h'
  have dy (i : Fin 2) : (d (.y i)) a = z (.x i) := by
    fin_cases i <;> simp [a, Derivation.leibniz, hd]
  have ec (e : PS →ₐ[O] PS) : e (C w) = C w := by
    rw [← algebraMap_ps_apply, e.commutes]
  by_cases hc : ¬IsUnit (z .c)
  · obtain ⟨e,he⟩ := coord_specialize center (fun i ↦ decide (i = .c))
      (by simpa using show z .c ∈ maximalIdeal PS from hc)
    simp only [decide_eq_true_eq] at he
    change ∀ i, e (z i) = if i = .c then 0 else z i at he
    refine singular (f := f) hπ (d .c) e hf (neg_ne_zero.mpr hw) ?_ ?_
    · rw [eqn, map_sub, map_mul, he, ite_eq_left rfl, zero_mul, ec, map_neg, zero_sub]
    · have ea : e a = a := by simp [a,he]
      rw [eqn, map_sub, deriv_C, sub_zero, Derivation.leibniz, hd, ite_eq_left rfl,
        smul_eq_mul, smul_eq_mul, mul_one, map_add, map_mul, ea, he, ite_eq_left rfl, zero_mul, zero_add]
      exact fun h ↦ nz (.x 0) (by rw [← dy]; exact deriv_dvd _ h)
  by_cases hx : ∃ i, IsUnit (z (.x i))
  · obtain ⟨i,hi⟩ := hx
    refine smooth (f := f) hπ (d (.y i)) hf ?_
    rw [eqn, map_sub, deriv_C, sub_zero, Derivation.leibniz, dy, hd, ite_eq_right (by simp),
      smul_zero, add_zero, smul_eq_mul]
    exact (not_not.mp hc).mul hi
  push Not at hx
  let p : Var → Bool := fun | .x _ => true | _ => false
  obtain ⟨e,he⟩ := coord_specialize center p (by
    intro i h
    cases i <;> first | contradiction | exact hx _)
  change ∀ i, e (z i) = if p i then 0 else z i at he
  have ea : e a = 0 := by simp [a,he,p]
  refine singular (f := f) hπ (d (.x 0)) e hf (neg_ne_zero.mpr hw) ?_ ?_
  · rw [eqn, map_sub, map_mul, ea, mul_zero, ec, map_neg, zero_sub]
  · have da : (d (.x 0)) a = z (.y 0) := by simp [a,Derivation.leibniz,hd]
    rw [eqn, map_sub, deriv_C, sub_zero, Derivation.leibniz, da, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, ea, zero_mul, add_zero, he, he]
    exact fun h ↦ ((prime_pi hπ).dvd_or_dvd h).elim (nz .c) (nz (.y 0))

lemma absolute (center : Var → O) {w : O} (hw : w ≠ 0)
    (hf : weight (coords center) - C w ∈ maximalIdeal PS) :
    (((base O).ps Var).quotient _ (span_ne_top hf)).AbsDomain := by
  apply absDomain_ps_relation _ hf (relation_prime _ hw hf).1
  intro T _ _ _ _
  let j := algebraMap O T
  have hn : j w ≠ 0 :=
    (map_ne_zero_iff j (FaithfulSMul.algebraMap_injective ..)).mpr hw
  have hz : map j ∘ coords center = coords (j ∘ center) := by
    funext i
    simp [coords]
  have hm := CNL.map_mem (map j) hf
  have e :
      map j (weight (coords center) - C w) =
        weight (coords (j ∘ center)) - C (j w) := by
    rw [map_sub, map_weight, hz, map_C]
  rw [e] at hm ⊢
  have hp := (relation_prime _ hn hm).2
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp

end RankOne

open RankOne Atlas MvPowerSeries Arith Arith.Local Filter
open Nat (Primes)
open scoped MvPowerSeries.WithPiTopology

variable {p q : Primes} {ρ : Res p} {P : RepO p q → Prop}

lemma rank_cover (he : ∃ s, Point ρ P s) (hb : Steady P)
    (ht : ∀ s, Point ρ P s → Tame s)
    {k : Kind} {w : OBar p} (hw : w ≠ 0) (hc : Centered ρ P k w) :
    ∀ᶠ F in largeCoeff p, Covered ρ P F := by
  obtain ⟨r,hr⟩ := hc
  obtain ⟨z₀,h₀,-⟩ := hr _ he.choose_spec
  filter_upwards [largeCoeff_fd p, center_large z₀, largeCoeff_mem_int w]
    with F hF ⟨c,hc⟩ ⟨v,hv⟩
  have hn : v ≠ 0 := by rintro rfl; rw [map_zero] at hv; exact hw hv.symm
  let A := Ambient F Var
  let f : A := weight (coords c) - C v
  have ev s (hs : Point ρ P s) :
      ∃ j : A →ₐ[integers F] OBar p, j f = 0 ∧
        fro (j ∘ coords c) k = phi s ∧ monod (j ∘ coords c) k = N s := by
    obtain ⟨z,hz,hw,h⟩ := hr s hs
    obtain ⟨j,hj⟩ := eval_center c z
      (fun i ↦ by rw [hc]; exact congrFun (hz.trans h₀.symm) i)
    have e : j ∘ coords c = z := funext hj
    refine ⟨j, ?_, by rw [e]; exact h⟩
    unfold f
    rw [map_sub, ← algebraMap_ps_apply, j.commutes, hv, sub_eq_zero, ← hw, ← e]
    exact map_weight j.toRingHom _
  have hf : f ∈ maximalIdeal A := by
    obtain ⟨j,hj,-⟩ := ev _ he.choose_spec
    exact fun h ↦ (h.map j).ne_zero hj
  let I := Ideal.span ({f} : Set A)
  let S := A.quotient I (span_ne_top hf)
  let mk := Ideal.Quotient.mkₐ (integers F) I
  let z : Var → S := mk ∘ coords c
  have hz : weight z = algebraMap _ _ v := by
    have h : mk f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    unfold f at h
    rw [map_sub, ← algebraMap_ps_apply, mk.commutes, sub_eq_zero] at h
    rw [← h]
    exact (map_weight mk.toRingHom _).symm
  have ha : S.AbsDomain := absolute c hn hf
  have hne : weight z ≠ 0 := hz.symm ▸
    letI := ha.domain
    (map_ne_zero_iff _
      (Module.isTorsionFree_iff_algebraMap_injective.mp ha.torsionFree)).mpr hn
  refine cover_tame hb he ht S ha _ _ (thin k S z hne v hz) ?_
  intro s hs
  obtain ⟨j,hj,h₁,h₂⟩ := ev s hs
  have hI : I ≤ RingHom.ker j := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hj)
  let u := Ideal.Quotient.liftₐ I j fun _ h ↦ hI h
  exact ⟨u, (map_fro u.toRingHom z k).trans h₁,
    (map_monod u.toRingHom z k).trans h₂⟩

public theorem assemblyStepDomains : Domains where
  unram := unram
  special _ ne r := cover_or_empty fun he ↦
    rank_cover he (steady_st r) (fun _ hs ↦ (special_phase ne hs).1)
      (q_nonzero _ _) (centered_st ne he)
  regular _ := regular
  mix h hd := cover_or_empty fun he ↦
    rank_cover he (steady_mix _) (fun _ hs ↦ hs.mix_tame h)
      (sub_ne_zero.mpr (mt Units.ext hd)) (centered_mix h hd)

end OAI.NumberTheory.Transcendence.Modularity.Seed
