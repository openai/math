module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.Sampling
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Irreducibility under specialization

With the ultrafilter sample, monic irreducible polynomials specialize
to irreducible polynomials: a monic factor has coefficients integral,
so interpolates.

Then apply this to quasi-finite domains: the specializations generically
each have at most one point.
-/

@[expose] public section
noncomputable section

open Function Filter Polynomial

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.Sample

variable {R S : Type} [CommRing R] [CommRing S]

private lemma monic_spec [Nontrivial S] (n : ℕ) (x : Fin n → S) :
    ∃ q : S[X], q.Monic ∧ q.natDegree = n ∧ ∀ i : Fin n, q.coeff i = x i := by
  classical
  let q := X ^ n + ofFn n x
  refine ⟨q,monic_X_pow_add (ofFn_degree_lt _),?_,?_⟩
  · apply natDegree_eq_of_degree_eq_some
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact ofFn_degree_lt _),
      degree_X_pow]
  · intro i
    rw [coeff_add, coeff_X_pow, ite_eq_right i.isLt.ne, zero_add,
        ofFn_coeff_eq_val_of_lt _ i.isLt]

private lemma monic_map [Nontrivial S]
    {n : ℕ} {q : R[X]} (hq : q.Monic) (hn : q.natDegree = n) (e : R →+* S)
    {f : S[X]} (hf : f.Monic) (hm : f.natDegree = n)
    (h : ∀ i : Fin n, e (q.coeff i) = f.coeff i) :
    q.map e = f := by
  ext i
  rcases lt_trichotomy i n with lt|rfl|gt
  · rw [coeff_map]; exact h ⟨_,lt⟩
  · rw [coeff_map, ← hm, coeff_natDegree, hm, ← hn,
      coeff_natDegree, hf.leadingCoeff, hq.leadingCoeff, map_one]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hq.natDegree_map,hn]),
      coeff_eq_zero_of_natDegree_lt (by rwa [hm])]

private lemma interp (s : Sample R) (e : s.I → R →+* ℚ)
    (he : ∀ᶠ i in s.filter, e i = s.ev i) (x : s.I → ℚ)
    (h : (RingHom.pi e).IsIntegralElem x) :
    ∃ a : R, ∀ᶠ i in s.filter, e i a = x i := by
  obtain ⟨p,hp,h⟩ := h
  rw [eval₂_eq_eval_map] at h
  obtain ⟨a,ha⟩ := s.lift p hp x (by
    filter_upwards [he] with i hi
    let g := Pi.evalRingHom (fun _ => ℚ) i
    rw [← hi]
    change (p.map (g.comp (RingHom.pi e))).eval (g x) = _
    rw [← Polynomial.map_map, eval_map_apply, h, map_zero])
  refine ⟨a,?_⟩
  filter_upwards [ha,he] with i hia hi
  rw [hi, hia]

private lemma integral_coeff (e : R →+* S) (p : R[X]) (hp : p.Monic)
    (q : S[X]) (hq : q.Monic) (hd : q ∣ p.map e) (j : ℕ) :
    e.IsIntegralElem (q.coeff j) := by
  let := e.toAlgebra
  exact isIntegral_coeff_of_dvd p q hp hq hd j

lemma monic_factor [Nontrivial R] (s : Sample R) (p : R[X]) (hp : p.Monic)
    (n : ℕ) (h : ∀ᶠ i in s.filter, ∃ f : ℚ[X], f.Monic ∧ f.natDegree = n ∧
      f ∣ p.map (s.ev i)) :
    ∃ g : R[X], g.Monic ∧ g.natDegree = n ∧ g ∣ p := by
  classical
  let Good (e : R →+* ℚ) := ∃ f : ℚ[X], f.Monic ∧ f.natDegree = n ∧ f ∣ p.map e
  change ∀ᶠ i in s.filter, Good (s.ev i) at h
  obtain ⟨i₀,hi₀⟩ := h.exists
  let e i := if Good (s.ev i) then s.ev i else s.ev i₀
  have he := h.mono (show ∀ i, _ → e i = s.ev i from fun _ hi => ite_eq_left hi)
  choose f mf nf df using (show ∀ i, Good (e i) from by intro i; unfold e; split <;> assumption)
  have : Nonempty s.I := ⟨i₀⟩
  obtain ⟨q,mq,nq,cq⟩ := monic_spec n (fun j i => (f i).coeff j)
  have dq : q ∣ p.map (RingHom.pi e) := by
    rw [← modByMonic_eq_zero_iff_dvd mq]
    ext j i
    let v := Pi.evalRingHom (fun _ => ℚ) i
    have mv : q.map v = f i :=
      monic_map mq nq v (mf i) (nf i) fun k => congrFun (cq k) i
    change v ((p.map (RingHom.pi e) %ₘ q).coeff j) = v (coeff 0 j)
    rw [← coeff_map, ← coeff_map, Polynomial.map_zero,
        map_modByMonic v mq, Polynomial.map_map, mv,
        show v.comp (RingHom.pi e) = e i by rfl,
        (modByMonic_eq_zero_iff_dvd (mf i)).mpr (df i)]
  choose a ha using fun j : Fin n =>
    s.interp e he _ (integral_coeff _ p hp q mq dq j)
  obtain ⟨g,mg,ng,cg⟩ := monic_spec n a
  refine ⟨g,mg,ng,?_⟩
  rw [← modByMonic_eq_zero_iff_dvd mg]
  ext j
  rw [coeff_zero]
  apply s.inj
  filter_upwards [eventually_all.mpr ha,he] with i hia hi
  have mv := monic_map mg ng (e i) (mf i) (nf i)
    (fun k => by rw [cg k, hia k, cq k])
  rw [← coeff_map, map_modByMonic _ mg, ← hi, mv,
      (modByMonic_eq_zero_iff_dvd (mf i)).mpr (df i), coeff_zero]

/-- Polynomial irreducibility version of HIT. -/
lemma irreducible [IsDomain R] (s : Sample R)
    {p : R[X]} (hp : p.Monic) (hi : Irreducible p) :
    ∀ᶠ i in s.filter, Irreducible (p.map (s.ev i)) := by
  let m := Finset.Ioc 0 (p.natDegree / 2)
  have h : ∀ᶠ i in s.filter, ∀ n ∈ m, ¬∃ f : ℚ[X], f.Monic ∧ f.natDegree = n ∧
      f ∣ p.map (s.ev i) := by
    refine (eventually_all_finset _).mpr fun n hn => Ultrafilter.eventually_not.mpr fun he => ?_
    obtain ⟨g,hg,rfl,hd⟩ := s.monic_factor p hp n he
    exact (hp.irreducible_iff_lt_natDegree_lt hi.ne_one).mp hi g hg hn hd
  filter_upwards [h] with i hi'
  have h1 : p.map (s.ev i) ≠ 1 := by
    intro e
    have hd : p.natDegree = 0 := by rw [← hp.natDegree_map (s.ev i), e, natDegree_one]
    exact hi.ne_one (hp.natDegree_eq_zero.mp hd)
  rw [(hp.map _).irreducible_iff_lt_natDegree_lt h1, hp.natDegree_map]
  exact fun q hq hd hdiv => hi' _ hd ⟨q,hq,rfl,hdiv⟩

open scoped TensorProduct nonZeroDivisors

variable [Algebra R S] [IsDomain R]

private lemma gen_aux
    (K T : Type) [Field K] [CommRing T] [Algebra R K] [IsFractionRing R K]
    [CharZero K] [Algebra K T] [Algebra R T] [IsScalarTower R K T]
    [Algebra S T] [IsScalarTower R S T]
    [IsLocalization (Algebra.algebraMapSubmonoid S R⁰) T]
    [IsDomain T] [Module.Finite K T]
    (inj : Injective (algebraMap S T)) :
    ∃ b : S, IsIntegral R b ∧ ∀ x : S, ∃ r : R, r ≠ 0 ∧ r • x ∈ Algebra.adjoin R ({b} : Set S) := by
  let := (IsField.of_isDomain_of_finite K T).toField
  obtain ⟨t,ht⟩ := Field.exists_primitive_element K T
  have ha : IsAlgebraic R t :=
    (IsFractionRing.isAlgebraic_iff R K T).mpr (.of_finite K t)
  obtain ⟨v,hv,hvt⟩ := ha.exists_integral_multiple
  obtain ⟨⟨b,⟨_,w,hw,rfl⟩⟩,hb⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid S R⁰) (v • t)
  have hb' : w • v • t = algebraMap S T b := by
    rw [Algebra.smul_def w, mul_comm, IsScalarTower.algebraMap_apply R S T]
    exact hb
  refine ⟨b,(isIntegral_algHom_iff (IsScalarTower.toAlgHom R S T) inj).mp ?_,?_⟩
  · rw [IsScalarTower.coe_toAlgHom', ← hb']
    exact hvt.smul w
  have ht' : Algebra.adjoin K ({t} : Set T) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (.of_finite K t), ht]
    rfl
  let σ := IsScalarTower.toAlgHom R S T
  have hgen : Algebra.adjoin K ({σ b} : Set T) = ⊤ := by
    apply top_unique
    rw [← ht', Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hne : algebraMap R K (w*v) ≠ 0 :=
      by simpa only [map_zero] using (IsFractionRing.injective R K).ne_iff.mpr
              (mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hw) hv)
    rw [← inv_smul_smul₀ hne t, algebraMap_smul, mul_smul, hb']
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _
  intro x
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hgen
  obtain ⟨p,hp⟩ := (show σ x ∈ (aeval (σ b) : K[X] →ₐ[K] T).range from hgen.symm ▸ Algebra.mem_top)
  obtain ⟨r,hr,eq⟩ := IsLocalization.integerNormalization_spec R⁰ p
  refine ⟨r,mem_nonZeroDivisors_iff_ne_zero.mp hr,?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨IsLocalization.integerNormalization R⁰ p,?_⟩
  apply (show Injective σ from inj)
  change aeval (σ b) p = _ at hp
  change σ (aeval b (IsLocalization.integerNormalization R⁰ p)) = _
  rw [← aeval_algHom_apply, ← aeval_map_algebraMap K, eq, ← algebraMap_smul K r, map_smul, hp, algebraMap_smul, map_smul]

variable [IsDomain S] [Algebra.QuasiFinite R S] [CharZero R]

private lemma gen (inj : Injective (algebraMap R S)) :
    ∃ b : S, IsIntegral R b ∧ ∀ x : S, ∃ r : R, r ≠ 0 ∧ r • x ∈ Algebra.adjoin R ({b} : Set S) := by
  let K := FractionRing R
  let T := K ⊗[R] S
  let : Algebra S T := Algebra.TensorProduct.rightAlgebra
  have hm : Algebra.algebraMapSubmonoid S R⁰ ≤ S⁰ := by
    rintro _ ⟨a,ha,rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    simpa only [map_zero] using inj.ne (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  have : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hm
  have : Module.Finite K T := .of_quasiFinite
  exact gen_aux K T (IsLocalization.injective T hm)

variable [Algebra.FiniteType R S] (s : Sample R)

/-- The integral primitive element generates after excluding one
denominator per element; at typical specializations it generates
uniformly. -/
private lemma gen_eventually (inj : Injective (algebraMap R S)) :
    ∃ b : S, IsIntegral R b ∧
      ∀ᶠ i in s.filter, ∀ x : S, ∃ r : R, s.ev i r ≠ 0 ∧
        r • x ∈ Algebra.adjoin R ({b} : Set S) := by
  obtain ⟨b,hb,hgen⟩ := gen inj
  obtain ⟨f,hf⟩ := Algebra.FiniteType.out (R := R) (A := S)
  let B := Algebra.adjoin R ({b} : Set S)
  have ev : ∀ᶠ i in s.filter, ∀ x ∈ f, ∃ r : R, s.ev i r ≠ 0 ∧ r • x ∈ B := by
    refine (eventually_all_finset _).mpr fun x _ => ?_
    obtain ⟨r,hr,hx⟩ := hgen x
    exact (s.dense hr).mono fun _ h => ⟨r,h,hx⟩
  refine ⟨b,hb,?_⟩
  filter_upwards [ev] with i hi x
  have hx : x ∈ Algebra.adjoin R (f : Set S) := by rw [hf]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hi x hx
  | algebraMap a => exact ⟨1,by simp,by rw [one_smul]; exact B.algebraMap_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨r,hr,hx⟩ := hx
    obtain ⟨t,ht,hy⟩ := hy
    refine ⟨r*t,by rw [map_mul]; exact mul_ne_zero hr ht,?_⟩
    rw [mul_smul, smul_add, smul_add, smul_comm r t x]
    exact add_mem (B.smul_mem hx _) (B.smul_mem hy _)
  | mul x y _ _ hx hy =>
    obtain ⟨r,hr,hx⟩ := hx
    obtain ⟨t,ht,hy⟩ := hy
    refine ⟨r*t,by rw [map_mul]; exact mul_ne_zero hr ht,?_⟩
    rw [mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
    exact mul_mem hx hy

/-- At most one prime of S over each typical parameter. -/
lemma unique_prime [Algebra ℚ R] (inj : Injective (algebraMap R S)) :
    ∀ᶠ i in s.filter, Set.Subsingleton {p : Ideal S |
      p.IsPrime ∧ Ideal.comap (algebraMap R S) p = RingHom.ker (s.ev i)} := by
  obtain ⟨b,hb,he⟩ := s.gen_eventually inj
  filter_upwards [he, s.irreducible (minpoly.monic hb) (minpoly.irreducible hb)] with i hi hm
  rintro p₁ ⟨hp₁,he₁⟩ p₂ ⟨hp₂,he₂⟩
  ext x
  obtain ⟨r,hr,hx⟩ := hi x
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q,hq : aeval b q = _⟩ := hx
  suffices key : ∀ p : Ideal S, p.IsPrime →
      Ideal.comap (algebraMap R S) p = RingHom.ker (s.ev i) →
      (x ∈ p ↔ (minpoly R b).map (s.ev i) ∣ q.map (s.ev i)) from
    (key p₁ hp₁ he₁).trans (key p₂ hp₂ he₂).symm
  intro p hp he
  let u := Ideal.Quotient.mk p
  have ker (a : R) : algebraMap R S a ∈ p ↔ s.ev i a = 0 := by
    rw [← Ideal.mem_comap, he, RingHom.mem_ker]
  have en : x ∈ p ↔ u (aeval b q) = 0 := by
    rw [hq, Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨p.mul_mem_left _, fun h => (hp.mem_or_mem h).resolve_left (mt (ker _).mp hr)⟩
  let v := (u.comp (algebraMap R S)).comp (algebraMap ℚ R)
  have base : v.comp (s.ev i) = u.comp (algebraMap R S) := by
    ext a
    refine (Ideal.Quotient.eq).mpr ?_
    rw [← map_sub, ker, map_sub, ← RingHom.comp_apply, RingHom.ext_rat
      ((s.ev i).comp (algebraMap ℚ R)) (RingHom.id ℚ), RingHom.id_apply, sub_self]
  let φ := eval₂RingHom v (u b)
  have spec (g : R[X]) : φ (g.map (s.ev i)) = u (aeval b g) := by
    unfold φ
    rw [coe_eval₂RingHom, eval₂_map, base, ← eval₂_map, eval₂_at_apply, aeval_def,
        eval₂_eq_eval_map]
  have zero : φ ((minpoly R b).map (s.ev i)) = 0 := by
    rw [spec, minpoly.aeval, map_zero]
  rw [en, ← spec]
  constructor
  · intro h
    refine hm.dvd_iff_not_isCoprime.mpr fun hc => ?_
    simpa [zero,h,IsCoprime] using hc.map φ
  · exact fun hd => zero_dvd_iff.mp (zero ▸ _root_.map_dvd φ hd)

end OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.Sample
