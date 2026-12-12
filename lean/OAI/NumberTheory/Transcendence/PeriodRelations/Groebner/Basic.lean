module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex

/-!
# Gröbner bases, basic notions

For Paper #3, especially §8 and Appendix A. Classical algebra here; algorithms
and degree bounds separate. Uses Mathlib monomial orders (in particular,
`MonomialOrder.degree` gives an exponent vector) and division.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

universe u

/-- Universe-specialized monomial orders, still covering all possible orders. -/
abbrev MonOrd (σ : Type u) := MonomialOrder.{u, u} σ

variable {σ : Type*} {K : Type*} [Field K]

variable (m : MonOrd σ) (I : Ideal (MvPolynomial σ K))

/-- Exponent vectors of leading terms. -/
def initial : Set (σ →₀ ℕ) := {d | ∃ p ∈ I, p ≠ 0 ∧ m.degree p = d}

def standard : Set (σ →₀ ℕ) := (initial m I)ᶜ

/-- Minimal missing exponent vectors for the standard lower set. -/
def corners : Set (σ →₀ ℕ) := {d | Minimal (· ∈ initial m I) d}

/-- A finite Gröbner basis. We take the convention of excluding zero
(polynomial 0 may always be removed). -/
structure IsGB (G : Finset (MvPolynomial σ K)) : Prop where
  mem : ∀ ⦃p⦄, p ∈ G → p ∈ I
  ne : ∀ ⦃p⦄, p ∈ G → p ≠ 0
  dvd : ∀ ⦃d⦄, d ∈ initial m I → ∃ p ∈ G, m.degree p ≤ d

/-- Reduced Gröbner basis. Degree minimality, monicity and
standard tails; these imply no two elements have the same leading monomial. -/
structure IsRGB (G : Finset (MvPolynomial σ K)) : Prop extends IsGB m I G where
  corner : ∀ ⦃p⦄, p ∈ G → m.degree p ∈ corners m I
  monic : ∀ ⦃p⦄, p ∈ G → m.Monic p
  tail : ∀ ⦃p⦄, p ∈ G → ∀ ⦃d⦄, d ∈ p.support → d ≠ m.degree p → d ∈ standard m I

/-- Degree-compatible order. -/
def graded : Prop := ∀ ⦃d e⦄, d ≼[m] e → Finsupp.degree d ≤ Finsupp.degree e

/-- Relation ideal. -/
def rel (k : Type*) [CommSemiring k] {A : Type*} [CommSemiring A] [Algebra k A]
    (x : σ → A) : Ideal (MvPolynomial σ k) := RingHom.ker (aeval x)

theorem mem_rel {k : Type*} [CommSemiring k] {A : Type*} [CommSemiring A] [Algebra k A]
    {x : σ → A} {p : MvPolynomial σ k} : p ∈ rel k x ↔ aeval x p = 0 :=
  RingHom.mem_ker

variable {m I} {d e : σ →₀ ℕ} {p q : MvPolynomial σ K} {G : Finset (MvPolynomial σ K)}

theorem degree_mem_initial (hp : p ∈ I) (hne : p ≠ 0) :
    m.degree p ∈ initial m I := ⟨_, hp, hne, rfl⟩

theorem degree_monomial_eq {c : K} (hc : c ≠ 0) :
    m.degree (monomial d c) = d := by
  classical
  rw [MonomialOrder.degree_monomial, ite_eq_right hc]

theorem initial_upper (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) :
    IsUpperSet (initial m I) := by
  rintro d e hle ⟨p, hp, hp0, rfl⟩
  have h : monomial (e - m.degree p) (1 : K) ≠ 0 := by simp
  refine ⟨_, I.mul_mem_left _ hp, mul_ne_zero h hp0, ?_⟩
  rw [MonomialOrder.degree_mul h hp0, degree_monomial_eq one_ne_zero, tsub_add_cancel_of_le hle]

theorem standard_lower (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) :
    IsLowerSet (standard m I) := (initial_upper m I).compl

theorem exists_corner (hd : d ∈ initial m I) :
    ∃ c ≤ d, c ∈ corners m I :=
  exists_minimal_le_of_wellFoundedLT (· ∈ initial m I) d hd

theorem wqo_monomials [Finite σ] : WellQuasiOrdered (fun d e : σ →₀ ℕ ↦ d ≤ e) := by
  intro f
  exact wellQuasiOrdered_le (fun i ↦ (f i : σ → ℕ))

theorem finite_corners (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) [Finite σ] :
    (corners m I).Finite :=
  IsAntichain.finite_of_wellQuasiOrdered
    (fun _ ha _ hb hne hab ↦ hne (Minimal.eq_of_ge hb ha.1 hab).symm)
    wqo_monomials

theorem lcomb_mem {ι : Type*} {p : ι → MvPolynomial σ K} (h : ∀ i, p i ∈ I)
    (g : ι →₀ MvPolynomial σ K) :
    Finsupp.linearCombination _ p g ∈ I := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact I.sum_mem fun i _ ↦ I.smul_mem _ (h i)

variable (m I)

theorem standard_isCompl :
    IsCompl (restrictSupport K (standard m I)) (I.restrictScalars K) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun p hp hp' ↦ ?_
    by_contra h
    exact (mem_restrictSupport_iff _).mp hp (m.degree_mem_support h)
      (degree_mem_initial hp' h)
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    obtain ⟨g, r, eq, _, hr⟩ :=
      m.div_set (B := {q | q ∈ I ∧ q ≠ 0}) (fun q hq ↦
        isUnit_iff_ne_zero.mpr (mt MonomialOrder.leadingCoeff_eq_zero_iff.mp hq.2)) p

    refine Submodule.mem_sup.mpr ⟨r, (mem_restrictSupport_iff _).mpr ?_, _,
      lcomb_mem (fun q ↦ q.2.1) g, (add_comm ..).trans eq.symm⟩
    rintro c hc ⟨q, hq, hq0, rfl⟩
    exact hr _ hc q ⟨hq, hq0⟩ le_rfl

/-- Normal form: remainder reduced modulo the ideal. -/
def nf : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  Submodule.projection _ _ (standard_isCompl m I)

theorem sub_nf_mem (p) : p - nf m I p ∈ I :=
  Submodule.sub_projection_mem (standard_isCompl m I) p

theorem support_nf (p) : ↑(nf m I p).support ⊆ standard m I :=
  (mem_restrictSupport_iff _).mp (Submodule.projection_apply_mem ..)

variable {m I}

theorem nf_eq_zero : nf m I p = 0 ↔ p ∈ I := by
  rw [← LinearMap.mem_ker, nf, Submodule.ker_projection]
  rfl

theorem nf_eq_self : nf m I p = p ↔ ↑p.support ⊆ standard m I := by
  rw [nf, Submodule.projection_eq_self_iff, mem_restrictSupport_iff]

theorem nf_eq_nf : nf m I p = nf m I q ↔ p - q ∈ I := by
  rw [← sub_eq_zero, ← map_sub, nf_eq_zero]

theorem nf_eq : nf m I p = q ↔ p - q ∈ I ∧ ↑q.support ⊆ standard m I :=
  ⟨by rintro rfl; exact ⟨sub_nf_mem .., support_nf ..⟩,
    fun h ↦ (nf_eq_nf.mpr h.1).trans (nf_eq_self.mpr h.2)⟩

theorem nf_monomial (hd : d ∈ standard m I) (c : K) :
    nf m I (monomial d c) = monomial d c := by
  apply nf_eq_self.mpr
  intro e he
  rwa [Finset.mem_singleton.mp (support_monomial_subset he)]

theorem degree_nf_le (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) (p) :
    m.degree (nf m I p) ≼[m] m.degree p := by
  by_contra! h
  have hne : nf m I p ≠ 0 := by
    intro hn
    rw [hn, MonomialOrder.degree_zero, map_zero] at h
    exact not_lt_of_ge (m.zero_le _) h
  apply support_nf m I p (m.degree_mem_support hne)
  refine ⟨_, ?_, sub_ne_zero.mpr ?_, m.degree_sub_of_lt h⟩
  · simpa only [neg_sub] using I.neg_mem (sub_nf_mem m I p)
  · intro he
    rw [he] at h
    exact (lt_irrefl _ h)

theorem deg_le_of_valid {p : MvPolynomial σ K}
    (h : ∀ e ∈ p.support, e ≼[m] d) :
    m.degree p ≼[m] d := by
  by_cases hp : p = 0
  · rw [hp, MonomialOrder.degree_zero, map_zero]; exact m.zero_le _
  · exact h _ (m.degree_mem_support hp)

/-- Canonical relation row for a monomial, zero if standard. -/
def row (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) (d : σ →₀ ℕ) :
    MvPolynomial σ K := monomial d 1 - nf m I (monomial d 1)

theorem row_mem (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) (d) : row m I d ∈ I :=
  sub_nf_mem ..

theorem coeff_row (h : d ∈ initial m I) : AddMonoidAlgebra.coeff (row m I d) d = 1 := by
  classical
  rw [row, coeff_sub, coeff_monomial, ite_eq_left rfl]
  have h0 : AddMonoidAlgebra.coeff (nf m I (monomial d 1)) d = 0 := by
    by_contra hn
    exact support_nf m I _ (mem_support_iff.mpr hn) h
  rw [h0, sub_zero]

theorem degree_row (h : d ∈ initial m I) : m.degree (row m I d) = d := by
  apply m.toSyn.injective
  refine le_antisymm ?_ (m.le_degree (mem_support_iff.mpr (by rw [coeff_row h]; exact one_ne_zero)))
  unfold row
  refine le_trans m.degree_sub_le ?_
  rw [max_eq_left (degree_nf_le ..), degree_monomial_eq one_ne_zero]

theorem row_monic (h : d ∈ initial m I) : m.Monic (row m I d) := by
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, degree_row h, coeff_row h]

theorem row_tail (he : e ∈ (row m I d).support) (hne : e ≠ d) :
    e ∈ standard m I := by
  classical
  rw [mem_support_iff, row, coeff_sub, coeff_monomial, ite_eq_right hne.symm,
    zero_sub, neg_ne_zero] at he
  exact support_nf m I _ (mem_support_iff.mpr he)

theorem row_eq
    (hp : p ∈ I) (hc : AddMonoidAlgebra.coeff p d = 1)
    (ht : ∀ e ∈ p.support, e ≠ d → e ∈ standard m I) :
    row m I d = p := by
  classical
  rw [row, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
  symm
  rw [nf_eq, sub_sub_cancel]
  refine ⟨hp, fun e he ↦ ?_⟩
  replace he := mem_support_iff.mp he
  rw [coeff_sub, coeff_monomial] at he
  by_cases hd : e = d
  · rw [hd, ite_eq_left rfl, hc, sub_self] at he
    exact (he rfl).elim
  rw [ite_eq_right (Ne.symm hd), zero_sub, neg_ne_zero] at he
  exact ht e (mem_support_iff.mpr he) hd

theorem IsGB.degree_initial (h : IsGB m I G) (hp : p ∈ G) :
    m.degree p ∈ initial m I :=
  degree_mem_initial (h.mem hp) (h.ne hp)

theorem IsGB.initial_iff (h : IsGB m I G) :
    d ∈ initial m I ↔ ∃ p ∈ G, m.degree p ≤ d :=
  ⟨fun hd => h.dvd hd, by
    rintro ⟨p, hp, hpd⟩
    exact initial_upper m I hpd (h.degree_initial hp)⟩

theorem IsGB.standard_iff (h : IsGB m I G) :
    d ∈ standard m I ↔ ∀ p ∈ G, ¬ m.degree p ≤ d := by
  simp [standard, h.initial_iff]

theorem IsGB.has_corner (h : IsGB m I G) (hd : d ∈ corners m I) :
    ∃ p ∈ G, m.degree p = d := by
  obtain ⟨p, hp, hpd⟩ := h.dvd hd.1
  exact ⟨p, hp, (Minimal.eq_of_ge hd (h.degree_initial hp) hpd).symm⟩

theorem IsRGB.row_degree (h : IsRGB m I G) (hp : p ∈ G) :
    row m I (m.degree p) = p :=
  row_eq (h.mem hp) (h.monic hp) (fun _ he => h.tail hp he)

theorem IsRGB.mem_iff (h : IsRGB m I G) :
    p ∈ G ↔ ∃ d ∈ corners m I, row m I d = p := by
  refine ⟨fun hp ↦ ⟨_, h.corner hp, h.row_degree hp⟩, ?_⟩
  rintro ⟨d, hd, rfl⟩
  obtain ⟨q, hq, rfl⟩ := h.has_corner hd
  rwa [h.row_degree hq]

theorem IsRGB.injOn_degree (h : IsRGB m I G) : Set.InjOn m.degree (G : Set (MvPolynomial σ K)) :=
  fun _ hp _ hq he ↦
    (h.row_degree hp).symm.trans ((congrArg _ he).trans (h.row_degree hq))

theorem IsRGB.unique (h : IsRGB m I G) {H} (h' : IsRGB m I H) : G = H := by
  ext p
  rw [h.mem_iff, h'.mem_iff]

section
variable [Finite σ]

/-- Reduced Gröbner basis. -/
def rgb (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) : Finset (MvPolynomial σ K) :=
  ((finite_corners m I).image (row m I)).toFinset

theorem mem_rgb :
    p ∈ rgb m I ↔ ∃ d ∈ corners m I, row m I d = p := by
  simp [rgb]

theorem isRGB_rgb (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) :
    IsRGB m I (rgb m I) where
  mem := by
    simp only [mem_rgb]
    rintro _ ⟨d, -, rfl⟩
    exact row_mem ..
  ne := by
    simp only [mem_rgb]
    rintro _ ⟨d, hd, rfl⟩
    exact (row_monic hd.1).ne_zero
  dvd _ hd := by
    obtain ⟨c, hcd, hc⟩ := exists_corner hd
    exact ⟨row m I c, mem_rgb.mpr ⟨c, hc, rfl⟩, by rwa [degree_row hc.1]⟩
  corner := by
    simp only [mem_rgb]
    rintro _ ⟨d, hd, rfl⟩
    rwa [degree_row hd.1]
  monic := by
    simp only [mem_rgb]
    rintro _ ⟨d, hd, rfl⟩
    exact row_monic hd.1
  tail := by
    simp only [mem_rgb]
    rintro _ ⟨d, hd, rfl⟩ e he
    rw [degree_row hd.1]
    exact row_tail he

theorem IsRGB.eq_rgb (h : IsRGB m I G) : G = rgb m I :=
  h.unique (isRGB_rgb ..)

theorem isRGB_iff : IsRGB m I G ↔ G = rgb m I :=
  ⟨IsRGB.eq_rgb, by rintro rfl; exact isRGB_rgb ..⟩
end

theorem IsGB.span (h : IsGB m I G) : Ideal.span (G : Set _) = I := by
  refine le_antisymm (Ideal.span_le.mpr fun _ hp ↦ h.mem hp) ?_
  intro p hp
  obtain ⟨g, r, eq, _, hr⟩ :=
    m.div_set (B := (G : Set _)) (fun q hq ↦
      isUnit_iff_ne_zero.mpr (mt MonomialOrder.leadingCoeff_eq_zero_iff.mp (h.ne hq))) p
  have he : nf m I p = r := by
    rw [nf_eq]
    refine ⟨?_, fun d hd ↦ h.standard_iff.mpr (hr d hd)⟩
    rw [eq, add_sub_cancel_right]
    exact lcomb_mem (fun q ↦ h.mem q.2) g
  rw [nf_eq_zero.mpr hp] at he
  rw [eq, ← he, add_zero]
  exact lcomb_mem (fun q ↦ Ideal.subset_span q.2) g

/-- To verify the Gröbner property for a finite subset, it suffices to show
there are no nonzero relations supported on the *proposed* standard set. -/
theorem isGB_of_zero
    (hmem : ∀ q ∈ G, q ∈ I) (hne : ∀ q ∈ G, q ≠ 0)
    (hzero : ∀ r ∈ I, (∀ d ∈ r.support, ∀ q ∈ G, ¬ m.degree q ≤ d) → r = 0) :
    IsGB m I G where
  mem := hmem
  ne := hne
  dvd := by
    rintro d ⟨p, hp, hp0, rfl⟩
    obtain ⟨g, r, eq, hd, hr⟩ := m.div_set (B := (G : Set _)) (fun q hq ↦
      isUnit_iff_ne_zero.mpr (mt MonomialOrder.leadingCoeff_eq_zero_iff.mp (hne q hq))) p
    have hr0 : r = 0 := by
      refine hzero r ?_ hr
      rw [← (eq_sub_iff_add_eq'.mpr eq.symm).symm]
      exact I.sub_mem hp (lcomb_mem (fun q ↦ hmem _ q.2) g)
    rw [hr0, add_zero, Finsupp.linearCombination_apply, Finsupp.sum] at eq
    have hn := mem_support_iff.mp (m.degree_mem_support hp0)
    conv_lhs at hn => arg 1; rw [eq]
    rw [coeff_sum] at hn
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [smul_eq_mul, mul_comm] at hq
    have he := m.toSyn.injective (le_antisymm (hd q) (m.le_degree (mem_support_iff.mpr hq)))

    have hg : g q ≠ 0 := by
      intro he
      rw [he, mul_zero] at hq
      exact hq rfl
    refine ⟨q, q.property, ?_⟩
    rw [← he, m.degree_mul (hne _ q.2) hg]
    exact le_self_add

theorem IsGB.zero (h : IsGB m I G) (p) (hp : p ∈ I)
    (hsupp : ∀ d ∈ p.support, ∀ q ∈ G, ¬ m.degree q ≤ d) : p = 0 := by
  by_contra hn
  obtain ⟨q, hq, le⟩ := h.dvd (degree_mem_initial hp hn)
  exact hsupp _ (m.degree_mem_support hn) q hq le

theorem isRGB_of_isGB (h : IsGB m I G)
    (monic : ∀ p ∈ G, m.Monic p)
    (irr : ∀ p ∈ G, ∀ d ∈ p.support, ∀ q ∈ G,
      m.degree q ≤ d → d = m.degree p ∧ m.degree q = m.degree p) :
    IsRGB m I G where
  toIsGB := h
  monic := monic
  tail _ hp _ he hne := h.standard_iff.mpr fun q hq hle =>
    hne (irr _ hp _ he q hq hle).1
  corner _ hp := by
    refine ⟨h.degree_initial hp, fun d hd hle ↦ ?_⟩
    obtain ⟨q, hq, hqd⟩ := h.dvd hd
    rwa [← (irr _ hp _ (m.degree_mem_support (h.ne hp)) q hq (le_trans hqd hle)).2]

theorem IsRGB.irr (h : IsRGB m I G) (hp : p ∈ G) (he : d ∈ p.support)
    (hq : q ∈ G) (hle : m.degree q ≤ d) : d = m.degree p ∧ q = p := by
  by_cases hne : d = m.degree p
  · refine ⟨hne, h.injOn_degree hq hp ?_⟩
    exact (Minimal.eq_of_ge (h.corner hp) (h.degree_initial hq) (hne ▸ hle)).symm
  exact (h.standard_iff.mp (h.tail hp he hne) q hq hle).elim

theorem initial_mono {J} (le : I ≤ J) : initial m I ⊆ initial m J := by
  rintro d ⟨p, hp, hp0, he⟩
  exact ⟨p, le hp, hp0, he⟩

theorem eq_of_initial {J} (le : I ≤ J) (h : initial m J ⊆ initial m I) : I = J := by
  apply le_antisymm le
  intro p hp
  apply (nf_eq_zero (m := m)).mp
  by_contra hn
  have hn' : nf m I p ∈ J := by
    simpa only [sub_sub_cancel] using J.sub_mem hp (le (sub_nf_mem m I p))
  exact support_nf m I p (m.degree_mem_support hn)
    (h (degree_mem_initial hn' hn))

/-- Monomials in elements of a commutative monoid. -/
def mpow {A : Type*} [CommMonoid A] (x : σ → A) (d : σ →₀ ℕ) : A :=
  d.prod fun i n => x i ^ n

section
variable {A : Type*} [CommMonoid A] (x : σ → A)

@[simp] theorem mpow_zero : mpow x 0 = 1 := by simp [mpow]

@[simp] theorem mpow_single (i : σ) (n : ℕ) : mpow x (.single i n) = x i ^ n := by
  simp [mpow]

theorem mpow_add (d e : σ →₀ ℕ) : mpow x (d + e) = mpow x d * mpow x e := by
  exact Finsupp.prod_add_index' (by simp) (by simp [pow_add])
end

section
variable {A : Type*} [CommRing A] [Algebra K A] (x : σ → A)

theorem aeval_mon (c : K) : aeval x (monomial d c) = c • mpow x d := by
  rw [aeval_monomial, Algebra.smul_def, mpow]

theorem aeval_sum_support (p : MvPolynomial σ K) :
    aeval x p = ∑ d ∈ p.support, coeff d p • mpow x d := by
  conv_lhs => rhs; rw [p.as_sum]
  simp_rw [map_sum, aeval_mon]

theorem li_mpow_iff (S : Set (σ →₀ ℕ)) :
    LinearIndepOn K (mpow x) S ↔
      ∀ p ∈ rel K x, ↑p.support ⊆ S → p = 0 := by
  classical

  rw [linearIndepOn_iff']
  constructor
  · intro h p hp hs
    rw [mem_rel, aeval_sum_support] at hp
    ext d
    change p.coeff d = 0
    by_contra hn
    exact hn (h p.support (fun i => coeff i p) hs hp d (mem_support_iff.mpr hn))
  · intro h t g ht hg i hi
    have h0 : ∑ j ∈ t, monomial j (g j) = 0 := by
      apply h
      · rw [mem_rel, map_sum]
        simpa only [aeval_mon] using hg
      intro d hd
      obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp (support_sum hd)
      obtain rfl : d = j := Finset.mem_singleton.mp (support_monomial_subset hdj)
      exact ht hj
    simpa [coeff_sum_apply, coeff_monomial_apply, hi] using congrArg (coeff i) h0

theorem li_mpow_standard (m : MonOrd σ) :
    LinearIndepOn K (mpow x) (standard m (rel K x)) :=
  (li_mpow_iff x _).mpr fun _ hp hs =>
    ((nf_eq_self.mpr hs).symm.trans (nf_eq_zero.mpr hp))

theorem aeval_nf (m : MonOrd σ) (p : MvPolynomial σ K) :
    aeval x (nf m (rel K x) p) = aeval x p :=
  (sub_eq_zero.mp (by rw [← map_sub]; exact mem_rel.mp (sub_nf_mem ..))).symm

theorem span_mpow_eq (S : Set (σ →₀ ℕ)) :
    Submodule.span K (mpow x '' S) =
      (restrictSupport K S).map (aeval x).toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨d, hd, rfl⟩
    refine ⟨monomial d 1, ?_, (aeval_mon ..).trans (one_smul ..)⟩
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro e he
    rwa [Finset.mem_singleton.mp (support_monomial_subset he)]
  · rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_restrictSupport_iff] at hp
    rw [AlgHom.toLinearMap_apply, aeval_sum_support]
    exact Submodule.sum_mem _ fun d hd =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hp hd, rfl⟩)

theorem mpow_mem_span_smaller_standard
    (h : d ∈ initial m (rel K x)) :
    mpow x d ∈ Submodule.span K (mpow x '' {e | e ≺[m] d ∧ e ∈ standard m (rel K x)}) := by
  rw [span_mpow_eq]
  refine ⟨nf m (rel K x) (monomial d 1), ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro e he
    have hs := support_nf _ _ _ he
    refine ⟨lt_of_le_of_ne ?_ ?_, hs⟩
    · simpa only [degree_monomial_eq one_ne_zero] using
        le_trans (m.le_degree he) (degree_nf_le ..)
    · intro heq; exact hs ((m.toSyn.injective heq) ▸ h)
  · rw [AlgHom.toLinearMap_apply, aeval_nf, aeval_mon, one_smul]

theorem initial_rel_iff :
    d ∈ initial m (rel K x) ↔
      mpow x d ∈ Submodule.span K (mpow x '' {e | e ≺[m] d}) := by
  refine ⟨fun h => Submodule.span_mono
    (Set.image_mono (fun _ he => he.1)) (mpow_mem_span_smaller_standard x h), fun h => ?_⟩
  rw [span_mpow_eq] at h
  obtain ⟨p, hp, he⟩ := Submodule.mem_map.mp h
  rw [mem_restrictSupport_iff] at hp
  have hc : d ∈ (monomial d 1 - p).support := by
    classical
    have hc : AddMonoidAlgebra.coeff p d = 0 := by
      by_contra hn
      exact lt_irrefl _ (hp (mem_support_iff.mpr hn))
    rw [mem_support_iff, coeff_sub, coeff_monomial, ite_eq_left rfl, hc, sub_zero]
    exact one_ne_zero
  refine ⟨monomial d 1 - p, ?_, ?_, ?_⟩
  · rw [mem_rel, map_sub, aeval_mon, one_smul, sub_eq_zero]
    exact he.symm
  · intro he
    rw [he, support_zero] at hc
    simp at hc
  · refine m.toSyn.injective (le_antisymm ?_ (m.le_degree hc))
    refine le_trans m.degree_sub_le ?_
    rw [degree_monomial_eq one_ne_zero]
    exact max_le le_rfl (deg_le_of_valid (fun e h => le_of_lt (hp h)))
end

theorem degree_le_totalDegree (m : MonOrd σ) (p : MvPolynomial σ K) :
    (m.degree p).degree ≤ p.totalDegree := by
  by_cases hp : p = 0
  · simp [hp]
  exact le_totalDegree (m.degree_mem_support hp)

theorem graded.degree_eq (h : graded m) (p : MvPolynomial σ K) :
    (m.degree p).degree = p.totalDegree :=
  -- cf. Mathlib `MvPolynomial.degree_degLexDegree`
  le_antisymm (degree_le_totalDegree ..)
    (Finset.sup_le fun _ he => h (m.le_degree he))

theorem graded.totalDegree_nf_le (h : graded m) (I : Ideal (MvPolynomial σ K)) (p) :
    (nf m I p).totalDegree ≤ p.totalDegree := by
  rw [← h.degree_eq, ← h.degree_eq p]
  exact h (degree_nf_le ..)

theorem degLex_graded [LinearOrder σ] [WellFoundedGT σ] :
    graded (MonomialOrder.degLex (σ := σ)) := by
  intro d e h
  exact Finsupp.DegLex.monotone_degree h

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
