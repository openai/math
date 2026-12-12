module

public import OAI.NumberTheory.Transcendence.Arith.Prime.CyclicTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Sampling
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Transcendence.Shared.PadicSpread
import all OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.Specialization
import all OAI.NumberTheory.Transcendence.CurvePeriods.Count.Lift

-- private imports: to reuse integral primitive element lemma, and to
-- reuse Jordan's lemma (derangements; short-ish but substantive).


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling

open Filter Function Polynomial
open scoped Topology TensorProduct
open Arith Local Prime.PIT

variable {ι : Type}

@[expose] public section

/-- Sampling without irreducibility. -/
structure Cloud [Finite ι] (u : Filter (Trial ι)) : Prop where
  neBot : u.NeBot
  integral : ∀ᶠ t in u, ∀ i, IsIntegral ℤ (t.x i)
  small : ∀ᶠ t in u, ∀ (σ : t.K →+* ℂ) i, ‖σ (t.x i)‖ ≤ 2
  dense {p : MvPolynomial ι ℚ} : p ≠ 0 → ∀ᶠ t in u, t.ev p ≠ 0
  tendsto_ma {κ : Type} [Finite κ] {P : MvPolynomial κ (MvPolynomial ι ℚ)}
    (h : Primitive P) :
    Tendsto (fun t : Trial ι ↦ ma (MvPolynomial.map t.ev P)) u
      (𝓝 (ma ((MvPolynomial.sumAlgEquiv ℚ κ ι).symm P)))

/-- Samples in prescribed local windows. -/
def LocalSamples (ι : Type) [Finite ι] : Prop :=
  ∀ {α : Type} [Finite α] (p : α → Nat.Primes), Injective p →
    ∀ (x : (j : α) → ι → ℚ_[p j]), (∀ j i, ‖x j i‖ = 1) →
    ∀ (r : α → ℝ), (∀ j, 0 < r j) →
    ∃ u : Filter (Trial ι), Cloud u ∧
      ∀ j, ∀ᶠ t in u, ∃ σ : t.K →+* ℚ_[p j], ∀ i, dist (σ (t.x i)) (x j i) < r j

def LocalSamplingExists : Prop :=
  ∀ (ι : Type) [Finite ι], LocalSamples ι

end

/-! ## Getting local windows -/

/-- Jordan + cyclic Chebotarev. -/
lemma singleton_of_local (cheb : CyclicChebotarev)
    (X : Type) [Finite X] [MulAction GQ X] [MulAction.IsPretransitive GQ X]
    (hc : IsLocallyConstant (MulAction.toPermHom GQ X))
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ (ρ : qbar →+* Qpbar p) (g : GQp p),
      ∃ x : X, resQ ρ g • x = x) :
    Subsingleton X := by
  let q := MulAction.toPermHom GQ X
  have : MulAction.IsPretransitive q.range X :=
    ⟨fun x y ↦ by
      obtain ⟨σ,hσ⟩ := MulAction.exists_smul_eq GQ x y
      exact ⟨⟨_,σ,rfl⟩, hσ⟩⟩
  apply CurvePeriods.Count.Frobenius.jordan_action q.range
  rintro ⟨_,σ,rfl⟩
  show ∃ x, q σ x = x
  by_contra hσ
  let Q (s : GQ) := ¬ ∃ x, q s x = x
  have hconj (s t : GQ) : Q (t * s * t⁻¹) ↔ Q s := by
    unfold Q
    rw [← (q t).exists_congr_right, map_mul, map_mul, map_inv]
    simp
  have hpow (s t : GQ) (m : ℕ) (e : q s = q t ^ m) : Q s → Q t := by
    rintro hs ⟨x,hx⟩
    exact hs ⟨x, by rw [e]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx _⟩
  have hlim := cheb _ q hc Q hconj
    (fun s t m n e e' ↦ ⟨hpow s t m e, hpow t s n e'⟩) (fun _ ↦ False)
    (h.mono fun _ hp ρ g _ ↦ ⟨False.elim, fun hq ↦ hq (hp ρ g)⟩)
  have hn : 0 < (q '' {s | Q s}).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,σ,hσ,rfl⟩
  have hd : 0 < (Set.range q).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
  exact (div_pos (Nat.cast_pos (α := ℝ) |>.mpr hn)
    (Nat.cast_pos.mpr hd)).ne' (tendsto_nhds_unique hlim (by simp))

lemma frequently_no_root (cheb : CyclicChebotarev)
    {f : ℚ[X]} (hm : f.Monic) (hi : Irreducible f) (hd : 1 < f.natDegree) :
    ∃ᶠ p : Nat.Primes in cofinite, ∀ x : ℚ_[p], aeval x f ≠ 0 := by
  let X := ↥(f.rootSet qbar)
  have hs : (f.map (algebraMap ℚ qbar)).Splits := IsAlgClosed.splits _
  have : MulAction.IsPretransitive GQ X := by
    refine ⟨fun x y ↦ ?_⟩
    have hx := (mem_rootSet.mp x.prop).2
    have he := minpoly.eq_of_irreducible_of_monic hi (mem_rootSet.mp y.prop).2 hm
    obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root (K := ℚ)
      (Algebra.IsAlgebraic.isAlgebraic y.val) (x := x.val) (by rwa [← he])
    exact ⟨σ, Subtype.ext hσ⟩
  by_contra! bad
  have key : Subsingleton X := by
    apply singleton_of_local cheb
    · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ ↦ ?_
      have : ∀ᶠ τ in 𝓝 σ, ∀ x : X, τ x.val = σ x.val :=
        eventually_all.mpr fun x ↦ eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _) _
      exact this.mono fun _ h ↦ Equiv.ext fun x ↦ Subtype.ext (h x)
    filter_upwards [bad] with p hp ρ g
    obtain ⟨x,hx⟩ := hp
    have hy : algebraMap ℚ_[p] (Qpbar p) x ∈ f.rootSet (Qpbar p) := by
      rw [mem_rootSet, aeval_algebraMap_apply, hx, map_zero]
      exact ⟨hm.ne_zero, rfl⟩
    rw [← hs.image_rootSet ρ.toRatAlgHom] at hy
    obtain ⟨z,hz,e : ρ _ = _⟩ := hy
    refine ⟨⟨z,hz⟩, Subtype.ext (show resQ ρ g z = z from ρ.injective ?_)⟩
    rw [resQ_apply, e, g.commutes]
  exact hd.not_ge ((card_rootSet_eq_natDegree hi.separable hs).ge.trans
    (Fintype.card_le_one_iff_subsingleton.mpr key))

local notation "ℛ" => MvPolynomial ι ℚ
local notation "atₚ" x:max => AlgHom.toRingHom (MvPolynomial.aeval (R := ℚ) x)

lemma persists {p : Nat.Primes} {x : ι → ℚ_[p]}
    {f : ℛ[X]} (hf : f.Monic) (hx : ∀ z, (f.map (atₚ x)).eval z ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ z, (f.map (atₚ y)).eval z ≠ 0 := by
  let P (y : ι → ℚ_[p]) := f.map (atₚ y)
  have d (y) : (P y).natDegree = f.natDegree := hf.natDegree_map _
  have m (y) : (P y).Monic := hf.map _
  have c (k) : Continuous fun y ↦ (P y).coeff k := by
    simp only [P, coeff_map]
    change Continuous fun y ↦ MvPolynomial.aeval y (f.coeff k)
    simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
    exact MvPolynomial.continuous_eval _
  have ce : Continuous fun t : (_ → ℚ_[p]) × ℚ_[p] ↦ (P t.1).eval t.2 := by
    simp_rw [eval_eq_sum_range, d]
    exact continuous_finsetSum _ fun k _ ↦
      ((c k).comp continuous_fst).mul (continuous_snd.pow _)
  have cb : Continuous fun y ↦ ((P y).cauchyBound : ℝ) := by
    simp_rw [cauchyBound, d, fun y ↦ (m y).leadingCoeff, nnnorm_one, div_one]
    exact NNReal.continuous_coe.comp
      ((Continuous.finset_sup_apply fun k _ ↦ (c k).nnnorm).add continuous_const)
  obtain ⟨r,hr⟩ := exists_gt ((P x).cauchyBound : ℝ)
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ Metric.closedBall 0 r, (P y).eval z ≠ 0 :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun z _ ↦
      ce.continuousAt.eventually_ne (hx z)
  filter_upwards [h, cb.continuousAt.eventually (gt_mem_nhds hr)] with y hy hy' z hz
  apply hy z _ hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_lt (lt_trans
    (show ‖z‖ < (P y).cauchyBound from IsRoot.norm_lt_cauchyBound (m y).ne_zero hz)
    hy')

lemma window [Finite ι] (cheb : CyclicChebotarev) {f : ℛ[X]}
    (hm : f.Monic) (hi : Irreducible f) (hd : 1 < f.natDegree) :
    ∃ᶠ p : Nat.Primes in cofinite, ∃ x : ι → ℚ_[p], (∀ i, ‖x i‖ = 1) ∧
      ∃ r > (0 : ℝ), ∀ y : ι → ℚ_[p], (∀ i, dist (y i) (x i) < r) →
        ∀ z, (f.map (atₚ y)).eval z ≠ 0 := by
  let := Fintype.ofFinite ι
  let s := OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.sample ι
  obtain ⟨a,ha,hx⟩ := ((s.irreducible hm hi).and
    (eventually_all.mpr fun i ↦ s.dense (MvPolynomial.X_ne_zero i))).exists
  have h := frequently_no_root cheb (hm.map _) ha (by rwa [hm.natDegree_map])
  let x (p : Nat.Primes) (i) := algebraMap ℚ ℚ_[p] (s.ev a (MvPolynomial.X i))
  have unit : ∀ᶠ p : Nat.Primes in cofinite, ∀ i, ‖x p i‖ = 1 := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [primes_eventually_norm_eq_one.{0}
      (Algebra.IsAlgebraic.isAlgebraic _) (hx i)] with p hp
    exact hp _ _
  refine (h.and_eventually unit).mono ?_
  rintro p ⟨hp,hu⟩
  have he : (atₚ (x p)) = (algebraMap ℚ ℚ_[p]).comp (s.ev a) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_rat ..) (fun i ↦ MvPolynomial.aeval_X ..)
  obtain ⟨r,hr,hw⟩ := Metric.eventually_nhds_iff.mp (persists (x := x p) hm (by
    intro z
    rw [he, ← Polynomial.map_map, eval_map]
    exact hp z))
  exact ⟨_,hu,r,hr,fun _ hy ↦ hw ((dist_pi_lt_iff hr).mpr hy)⟩

/-! ## Simultaneous tests -/

lemma choose_fresh {α β : Type} [Finite α] {P : α → β → Prop}
    (h : ∀ i, ∃ᶠ y in cofinite, P i y) :
    ∃ f, Injective f ∧ ∀ i, P i (f i) := by
  classical
  let := linearOrderOfSTO (WellOrderingRel (α := α))
  choose g hg hne using show ∀ i (v : ∀ j, j < i → β), ∃ y, P i y ∧ (∀ j hj, v j hj ≠ y) from by
    intro i v
    have : ∀ᶠ y in cofinite, ∀ j hj, v j hj ≠ y :=
      eventually_all.mpr fun j ↦ eventually_all.mpr fun hj ↦
        (eventually_cofinite_ne _).mono fun _ ↦ Ne.symm
    exact ((h i).and_eventually this).exists
  let f := wellFounded_lt.fix (C := fun _ ↦ β) g
  have e (i) : f i = g i (fun j _ ↦ f j) := WellFounded.fix_eq _ _ _
  have inj (i j) (h : i < j) : f i ≠ f j := by
    rw [e j]
    exact hne _ (fun k _ ↦ f k) i h
  refine ⟨f, fun i j h ↦ ?_, fun i ↦ by rw [e]; exact hg ..⟩
  exact le_antisymm (not_lt.mp fun l ↦ inj _ _ l h.symm) (not_lt.mp fun l ↦ inj _ _ l h)

-- Adapted from OAI.NumberTheory.Transcendence.SemialgebraicVolume.Preparation.bind_ne; here need higher universes.
public lemma neBot_bind {A B : Type*} (u : Filter A) (v : A → Filter B)
    [u.NeBot] (hv : ∀ i, (v i).NeBot) :
    (u.bind v).NeBot := by
  constructor
  intro e
  have : ∀ᶠ _ in u.bind v, False := by simp [e]
  exact (eventually_bind.mp this).exists.choose_spec.exists.choose_spec

lemma no_root [Finite ι] (cheb : CyclicChebotarev) (h : LocalSamples ι) :
    ∃ u : Filter (Trial ι), Cloud u ∧
      ∀ f : ℛ[X], f.Monic → Irreducible f → 1 < f.natDegree →
        ∀ᶠ t in u, ∀ z, (f.map t.ev).eval z ≠ 0 := by
  let A := {f : ℛ[X] // f.Monic ∧ Irreducible f ∧ 1 < f.natDegree}
  have finite (s : Finset A) : ∃ u : Filter (Trial ι), Cloud u ∧
      ∀ f : A, f ∈ s → ∀ᶠ t in u, ∀ z, (f.val.map t.ev).eval z ≠ 0 := by
    obtain ⟨p,hp,w⟩ := choose_fresh fun j : s ↦
      window cheb j.val.property.1 j.val.property.2.1 j.val.property.2.2
    choose x hx r hr avoid using w
    obtain ⟨u,hu,meet⟩ := h p hp x hx r hr
    refine ⟨u,hu,fun f hf ↦ ?_⟩
    let j : s := ⟨f,hf⟩
    filter_upwards [meet j] with t ht z hz
    obtain ⟨σ,hσ⟩ := ht
    have he : (atₚ (σ ∘ t.x)) = σ.comp t.ev := by
      apply MvPolynomial.ringHom_ext' (RingHom.ext_rat ..)
      simp [Trial.ev]
    apply avoid j (σ ∘ t.x) hσ (σ z)
    rw [he, ← Polynomial.map_map, eval_map_apply]
    change σ ((f.val.map t.ev).eval z) = 0
    rw [hz, map_zero]
  choose u hu avoid using finite
  refine ⟨atTop.bind u, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact neBot_bind _ _ fun s ↦ (hu s).neBot
  · exact eventually_bind.mpr (Eventually.of_forall fun s ↦ (hu s).integral)
  · exact eventually_bind.mpr (Eventually.of_forall fun s ↦ (hu s).small)
  · intro f hf
    exact eventually_bind.mpr (Eventually.of_forall fun s ↦ (hu s).dense hf)
  · intro κ _ P hP t ht
    rw [mem_map]
    exact mem_bind.mpr ⟨Set.univ,univ_mem,fun s _ ↦ (hu s).tendsto_ma hP ht⟩
  · intro f hm hi hd
    exact eventually_bind.mpr ((eventually_finset_mem_atTop (⟨f,hm,hi,hd⟩ : A)).mono
      (fun s hs ↦ avoid s _ hs))

/-! ## From avoiding roots to irreducibility -/

section
variable {R : Type} [CommRing R] [IsDomain R]
variable {I : Type*} {u : Filter I} {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra R (K i)]

variable (dense : ∀ x : R, x ≠ 0 → ∀ᶠ i in u, algebraMap R (K i) x ≠ 0)
  (avoid : ∀ f : R[X], f.Monic → Irreducible f → 1 < f.natDegree →
    ∀ᶠ i in u, ∀ z, (f.map (algebraMap R (K i))).eval z ≠ 0)
include dense avoid

lemma reflect_domain_point {A : Type} [CommRing A] [Algebra R A] [Module.Finite R A]
    [IsDomain A] (h : ∃ᶠ i in u, Nonempty (A →ₐ[R] K i)) :
    Nonempty (A →ₐ[R] R) := by
  have hinj : Injective (algebraMap R A) := (injective_iff_map_eq_zero _).mpr <| by
    intro x hx
    by_contra hx0
    obtain ⟨i,⟨φ⟩,hφ⟩ := (h.and_eventually (dense x hx0)).exists
    exact hφ (by rw [← φ.commutes, hx, map_zero])
  have surj : Surjective (algebraMap R A) := by
    intro x
    have hx : IsIntegral R x := Algebra.IsIntegral.isIntegral _
    refine minpoly.natDegree_eq_one_iff.mp ?_
    by_contra hc
    have hd : 1 < (minpoly R x).natDegree := lt_of_le_of_ne (minpoly.natDegree_pos hx) (Ne.symm hc)
    obtain ⟨i,⟨φ⟩,hφ⟩ := (h.and_eventually
      (avoid _ (minpoly.monic hx) (minpoly.irreducible hx) hd)).exists
    apply hφ (φ x)
    rw [eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId R A) ⟨hinj,surj⟩).symm.toAlgHom⟩

variable [IsNoetherianRing R]

lemma reflect_point {A : Type} [CommRing A] [Algebra R A] [Module.Finite R A]
    (h : ∃ᶠ i in u, Nonempty (A →ₐ[R] K i)) :
    Nonempty (A →ₐ[R] R) := by
  have lift : ∃ᶠ i in u, ∃ P ∈ minimalPrimes A, Nonempty (A ⧸ P →ₐ[R] K i) := by
    apply h.mono
    rintro i ⟨φ⟩
    have := RingHom.ker_isPrime φ.toRingHom
    obtain ⟨P,hP,hPφ⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker φ.toRingHom) bot_le
    exact ⟨P,hP,⟨Ideal.Quotient.liftₐ P φ fun _ hx ↦ hPφ hx⟩⟩
  have := Algebra.FiniteType.isNoetherianRing R A
  obtain ⟨P,hP,often⟩ :=
    (frequently_exists_finite (minimalPrimes.finite_of_isNoetherianRing A)).mp lift
  have : P.IsPrime := hP.1.1
  obtain ⟨φ⟩ := reflect_domain_point dense avoid often
  exact ⟨φ.comp (Ideal.Quotient.mkₐ R P)⟩

lemma irr {f : R[X]} (hm : f.Monic) (hf : Irreducible f) :
    ∀ᶠ i in u, Irreducible (f.map (algebraMap R (K i))) := by
  by_contra bad
  let s := Finset.Ioc 0 (f.natDegree / 2)
  have : ∃ᶠ i in u, ∃ m ∈ s, ∃ g : (K i)[X], g.Monic ∧ g.natDegree = m ∧
      g ∣ f.map (algebraMap R (K i)) := by
    apply (not_eventually.mp bad).mono
    intro i hi
    have ne : f.map (algebraMap R (K i)) ≠ 1 :=
      fun e ↦ hf.ne_one (hm.natDegree_eq_zero.mp
        (by rw [← hm.natDegree_map (algebraMap R (K i)), e, natDegree_one]))
    rw [(hm.map _).irreducible_iff_lt_natDegree_lt ne, hm.natDegree_map] at hi
    push Not at hi
    obtain ⟨g,hg,d,h⟩ := hi
    exact ⟨_,d,g,hg,rfl,h⟩
  obtain ⟨m,hms,often⟩ := s.frequently_exists.mp this
  let k := f.natDegree - m
  have e : f.natDegree = m + k := by
    have := Finset.mem_Ioc.mp hms
    unfold k
    omega
  let p := MonicDegreeEq.mk f hm rfl
  let A := UniversalFactorizationRing m k e p
  have : ∃ᶠ i in u, Nonempty (A →ₐ[R] K i) := by
    apply often.mono
    rintro i ⟨g,hg,dg,j,hj⟩
    have mj := hg.of_mul_monic_left (hj ▸ hm.map (algebraMap R (K i)))
    have dj : j.natDegree = k := by
      apply add_left_cancel (a := m)
      rw [← e, ← dg, ← hg.natDegree_mul mj, ← hj, hm.natDegree_map]
    exact ⟨(UniversalFactorizationRing.homEquiv _ _ _ e p).symm
      ⟨⟨.mk _ hg dg, .mk _ mj dj⟩, hj.symm⟩⟩
  obtain ⟨φ⟩ := reflect_point dense avoid this
  obtain ⟨⟨g,j⟩,he⟩ := UniversalFactorizationRing.homEquiv R _ _ e p φ
  refine (hm.irreducible_iff_lt_natDegree_lt hf.ne_one).mp hf _
    g.monic (by rwa [g.natDegree]) ⟨j.val,?_⟩
  exact Polynomial.map_id.symm.trans he.symm

/-! ## Domain specializations -/

variable (T : Type) [CommRing T] [IsDomain T] [Algebra R T] [Algebra.Etale R T]

open PrimeSpectrum in
omit avoid [IsNoetherianRing R] [IsDomain R] in
lemma fiber_nontrivial : ∀ᶠ i in u, Nontrivial (K i ⊗[R] T) := by
  let q : PrimeSpectrum T := ⟨⊥,inferInstance⟩
  obtain ⟨_,⟨f,rfl⟩,hf,h⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_range_self (f := PrimeSpectrum.comap (algebraMap R T)) q)
    isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
  have hne : f ≠ 0 := by
    intro e
    exact (mem_basicOpen _ _).mp hf (by rw [e]; exact Ideal.zero_mem _)
  filter_upwards [dense f hne] with i hi
  let p : PrimeSpectrum R := ⟨_, RingHom.ker_isPrime (algebraMap R (K i))⟩
  have := p.nontrivial_iff_mem_rangeComap.mpr (h ((mem_basicOpen _ _).mpr hi))
  have := p.isPrime
  let φ := Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId R (K i)) le_rfl
    (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx)
  exact (Module.Flat.rTensor_preserves_injective_linearMap (M := T)
    φ.toLinearMap φ.injective).nontrivial

open Algebra.TensorProduct in
/-- Find an integral primitive element as in `OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.Specialize`.
Away from a Zariski exceptional set, this generates each fiber, by
finite type; fibers over our samples are then eventually fields by
nontriviality and specialization of irreducibles. -/
lemma fiber_domain [CharZero R] :
    ∀ᶠ i in u, IsDomain (K i ⊗[R] T) := by
  obtain ⟨b,hb,gen⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.Sample.gen (FaithfulSMul.algebraMap_injective R T)
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := T)
  have he : ∀ᶠ i in u, ∀ x ∈ s, ∃ r : R, algebraMap R (K i) r ≠ 0 ∧
      r • x ∈ Algebra.adjoin R ({b} : Set T) := by
    refine (eventually_all_finset s).mpr fun x _ ↦ ?_
    obtain ⟨r,hr,hx⟩ := gen x
    exact (dense _ hr).mono fun _ h ↦ ⟨r,h,hx⟩
  filter_upwards [fiber_nontrivial dense T, he,
    irr dense avoid (minpoly.monic hb) (minpoly.irreducible hb)] with i hnt hi hirr
  let j : T →ₐ[R] K i ⊗[R] T := includeRight
  let f := (minpoly R b).map (algebraMap R (K i))
  have : Fact (Irreducible f) := ⟨hirr⟩
  have hr : aeval (j b) f = 0 := by
    unfold f
    rw [aeval_map_algebraMap, aeval_algHom_apply,
      minpoly.aeval, map_zero]
  let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ..) (j b) hr
  have jb : j b ∈ φ.range := ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root ..⟩
  have le : Algebra.adjoin R ({b} : Set T) ≤ (φ.range.restrictScalars R).comap j :=
    Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr jb)
  have surj : Surjective φ := by
    apply φ.range_eq_top.mp
    apply top_unique
    rw [← adjoin_one_tmul_image_eq_top _ hs, Algebra.adjoin_le_iff]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨r,hr0,hx⟩ := hi x hx
    change j x ∈ φ.range
    rw [← inv_smul_smul₀ hr0 (j x), algebraMap_smul, ← map_smul]
    exact φ.range.smul_mem (le hx) _
  exact (RingEquiv.ofBijective φ ⟨φ.injective,surj⟩).isDomain_iff.mp inferInstance
end

public theorem EtaleSamplingExists.of_prerequisites (cheb : CyclicChebotarev)
    (local_samples : LocalSamplingExists) : EtaleSamplingExists := by
  intro ι _ T _ _ _ _
  obtain ⟨u,hu,avoid⟩ := no_root cheb (local_samples ι)
  refine ⟨u,hu.neBot,hu.integral,hu.small,hu.dense,?_,hu.tendsto_ma⟩
  let := fun t : Trial ι ↦ t.ev.toAlgebra
  exact fiber_domain (R := MvPolynomial ι ℚ) (fun _ ↦ hu.dense) avoid T

end OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling
