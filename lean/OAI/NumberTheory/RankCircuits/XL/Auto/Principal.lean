module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Level

/-!
# Principal levels
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace Level


/-- Product level `ball`. For N=0 this is by convention trivial level (top). -/
def full (N : ℕ) : Level :=
  fun q => ball q (N.factorization q.val)

lemma full_apply (N : ℕ) (q : Primes) :
    full N q = ball q (N.factorization q.val) := rfl

lemma full_of_not_dvd {N : ℕ} {q : Primes} (h : ¬ q.val ∣ N) :
    full N q = ⊤ := by
  simp [full, Nat.factorization_eq_zero_of_not_dvd h]

lemma good_full (N : ℕ) : (full N).Good where
  isOpen _ := isOpen_ball ..
  eventually_top := by
    by_cases h : N = 0
    · exact Eventually.of_forall fun q => by simp [full, h]
    exact (large_not_dvd h).mono fun _ d => full_of_not_dvd d

lemma full_anti {N M : ℕ} (hN : N ≠ 0) (h : M ∣ N) :
    full N ≤ full M :=
  fun q => ball_anti q
    ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN h) hN).mpr h _)

@[simp] lemma full_prime_power (q : Primes) (n : ℕ) :
    full (q.val ^ n) q = ball q n := by
  simp [full, q.property.factorization_pow]

/-- Product level `flag`. For N=0 this is by convention trivial level (top). -/
def gamma0 (N : ℕ) : Level :=
  fun q => flag q (N.factorization q.val)

lemma gamma0_apply (N : ℕ) (q : Primes) :
    gamma0 N q = flag q (N.factorization q.val) := rfl

lemma gamma0_of_not_dvd {N : ℕ} {q : Primes} (h : ¬ q.val ∣ N) :
    gamma0 N q = ⊤ := by
  simp [gamma0, Nat.factorization_eq_zero_of_not_dvd h]

lemma good_gamma0 (N : ℕ) : (gamma0 N).Good where
  isOpen _ := isOpen_flag ..
  eventually_top := by
    by_cases h : N = 0
    · exact Eventually.of_forall fun q => by simp [gamma0, h]
    exact (large_not_dvd h).mono fun _ d => gamma0_of_not_dvd d

lemma gamma0_anti {N M : ℕ} (hN : N ≠ 0) (h : M ∣ N) :
    gamma0 N ≤ gamma0 M :=
  fun q => flag_anti q
    ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN h) hN).mpr h _)

@[simp] lemma gamma0_prime_power (q : Primes) (n : ℕ) :
    gamma0 (q.val ^ n) q = flag q n := by
  simp [gamma0, q.property.factorization_pow]

/-- Product level `flagOne`. For N=0 this is by convention trivial level (top). -/
def gamma1 (N : ℕ) : Level :=
  fun q => flagOne q (N.factorization q.val)

lemma gamma1_apply (N : ℕ) (q : Primes) :
    gamma1 N q = flagOne q (N.factorization q.val) := rfl

lemma gamma1_of_not_dvd {N : ℕ} {q : Primes} (h : ¬ q.val ∣ N) :
    gamma1 N q = ⊤ := by
  simp [gamma1, Nat.factorization_eq_zero_of_not_dvd h]

lemma good_gamma1 (N : ℕ) : (gamma1 N).Good where
  isOpen _ := isOpen_flagOne ..
  eventually_top := by
    by_cases h : N = 0
    · exact Eventually.of_forall fun q => by simp [gamma1, h]
    exact (large_not_dvd h).mono fun _ d => gamma1_of_not_dvd d

lemma gamma1_anti {N M : ℕ} (hN : N ≠ 0) (h : M ∣ N) :
    gamma1 N ≤ gamma1 M :=
  fun q => flagOne_anti q
    ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN h) hN).mpr h _)

@[simp] lemma gamma1_prime_power (q : Primes) (n : ℕ) :
    gamma1 (q.val ^ n) q = flagOne q n := by
  simp [gamma1, q.property.factorization_pow]

lemma full_le_gamma1 (N : ℕ) : full N ≤ gamma1 N := fun _ => ball_le_flagOne ..

lemma gamma1_le_gamma0 (N : ℕ) : gamma1 N ≤ gamma0 N := fun _ => flagOne_le_flag ..

lemma central_gamma0 (N : ℕ) : (gamma0 N).Central :=
  (central_iff _).mpr fun _ _ => scalar_mem_flag ..

lemma mem_full (N : ℕ) [NeZero N] (k : KA) :
    k ∈ (full N).ka ↔ KA.res N k = 1 := by
  rw [mem_ka, ← map_one (KA.res N), KA.res_eq_iff]
  simp [full, mem_ball]

lemma full_ka (N : ℕ) [NeZero N] :
    (full N).ka = (KA.res N).ker :=
  SetLike.ext fun k => mem_full N k

instance (N : ℕ) : (full N).ka.Normal where
  conj_mem _ hx k :=
    (mem_ka ..).mpr fun q =>
      Subgroup.Normal.conj_mem (inferInstanceAs (ball q _).Normal) _
        ((mem_ka ..).mp hx q) (k q)

lemma mem_gamma0 (N : ℕ) [NeZero N] (k : KA) :
    k ∈ (gamma0 N).ka ↔ (KA.res N k).c = 0 := by
  rw [mem_ka, KA.res_c, ← map_zero (ZHat.res N), ZHat.res_eq_iff]
  simp [gamma0, mem_flag]

lemma mem_gamma1 (N : ℕ) [NeZero N] (k : KA) :
    k ∈ (gamma1 N).ka ↔ (KA.res N k).c = 0 ∧ (KA.res N k).d = 1 := by
  rw [mem_ka, KA.res_c, KA.res_d, ← map_zero (ZHat.res N), ← map_one (ZHat.res N)]
  simp_rw [ZHat.res_eq_iff]
  simp [gamma1, mem_flagOne, forall_and]

lemma directed_contains {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ι : Type*} [Nonempty ι] (s : ι → Set X) (sc : ∀ i, IsClosed (s i))
    (sd : Directed (· ⊇ ·) s) {U : Set X} (h : ∀ x, (∀ i, x ∈ s i) → U ∈ 𝓝 x) :
    ∃ i, s i ⊆ U := by
  obtain ⟨i,hi⟩ := isOpen_interior (s := U) |>.isClosed_compl.isCompact
    |>.elim_directed_family_closed s sc (by
      apply Set.disjoint_left.mpr
      intro x hn hx
      exact hn (mem_interior_iff_mem_nhds.mpr (h x (Set.mem_iInter.mp hx)))) sd
  refine ⟨i, fun x hx => interior_subset ?_⟩
  by_contra hn
  exact (Set.disjoint_left.mp hi hn) hx

lemma full_basis_ka :
    (𝓝 (1 : KA)).HasBasis (fun N => N ≠ 0) (fun N => ((full N).ka : Set KA)) := by
  constructor
  intro U
  constructor
  · intro h
    have : Nonempty {N : ℕ // N ≠ 0} := ⟨1, one_ne_zero⟩
    refine Exists.elim (directed_contains
      (fun N : {N : ℕ // N ≠ 0} => ((full N.val).ka : Set KA))
      (fun _ => (good_full _).isClosed_ka) ?_ (U := U) ?_) (fun N e => ⟨N.val,N.property,e⟩)
    · rintro ⟨N,hN⟩ ⟨M,hM⟩
      have hn := mul_ne_zero hN hM
      exact ⟨⟨N*M,hn⟩, ka_mono (full_anti hn (dvd_mul_right ..)),
        ka_mono (full_anti hn (dvd_mul_left ..))⟩
    · intro k hk
      have e : k = 1 := KA.ext_res fun N _ => by
        rw [map_one, ← mem_full]
        exact hk ⟨N,NeZero.ne N⟩
      rwa [e]
  · rintro ⟨N,_,h⟩
    exact mem_of_superset ((good_full N).isOpen_ka.mem_nhds (Subgroup.one_mem _)) h

lemma full_basis_ga :
    (𝓝 (1 : GA)).HasBasis (fun N => N ≠ 0) (fun N => ((full N).ga : Set GA)) := by
  rw [← map_one ig, ← isOpenEmbedding_ig.map_nhds_eq]
  exact full_basis_ka.map ig

lemma ka_le_iff {L M : Level} : L.ka ≤ M.ka ↔ L ≤ M :=
  ⟨fun h q x hx => (single_mem_ka ..).mp (h ((single_mem_ka L q x).mpr hx)), fun h => ka_mono h⟩

lemma ga_le_iff {L M : Level} : L.ga ≤ M.ga ↔ L ≤ M :=
  ⟨fun h q x hx => (hereK_mem_ga ..).mp (h ((hereK_mem_ga L q x).mpr hx)), fun h => ga_mono h⟩

lemma Good.exists_full {L : Level} (h : L.Good) :
    ∃ N, N ≠ 0 ∧ full N ≤ L := by
  obtain ⟨N,e,h⟩ := full_basis_ka.mem_iff.mp (h.isOpen_ka.mem_nhds (Subgroup.one_mem _))
  exact ⟨N,e,ka_le_iff.mp h⟩

/-- Principal mod q² at just q. -/
def tiny (q : Primes) := full (q.val ^ 2)

/-- Tiny plus center. -/
def neat (q : Primes) := (tiny q).plus

lemma tiny_le_neat (q : Primes) : tiny q ≤ neat q := le_plus _

@[simp] lemma tiny_self (q : Primes) : tiny q q = ball q 2 :=
  full_prime_power ..

lemma full_prime_power_ne {q l : Primes} (n : ℕ) (h : l ≠ q) :
    full (q.val ^ n) l = ⊤ := by
  apply full_of_not_dvd
  intro d
  exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.property q.property).mp
    (l.property.dvd_of_dvd_pow d)))

@[simp] lemma tiny_ne {q l : Primes} (h : l ≠ q) : tiny q l = ⊤ :=
  full_prime_power_ne _ h

@[simp] lemma neat_ne {q l : Primes} (h : l ≠ q) : neat q l = ⊤ :=
  top_unique (by simpa [h] using tiny_le_neat q l)

lemma good_tiny (q : Primes) : (tiny q).Good := good_full _

lemma good_neat (q : Primes) : (neat q).Good := (good_tiny q).plus

lemma central_neat (q : Primes) : (neat q).Central := central_plus _

end Level

lemma ball_basis (q : Primes) :
    (𝓝 (1 : Kq q)).HasBasis (fun _ => True) (fun n => (ball q n : Set (Kq q))) := by
  constructor
  intro U
  constructor
  · intro h
    have e : (fun k : KA => k q) ⁻¹' U ∈ 𝓝 (1 : KA) :=
      (continuous_apply q).continuousAt h
    obtain ⟨N,_,d⟩ := Level.full_basis_ka.mem_iff.mp e
    refine ⟨N.factorization q.val, trivial, fun x hx => ?_⟩
    have : KA.single q x q ∈ U := d ((Level.single_mem_ka (Level.full N) q x).mpr hx)
    rwa [KA.single_self] at this
  · rintro ⟨n,_,h⟩
    exact mem_of_superset ((isOpen_ball q n).mem_nhds (Subgroup.one_mem _)) h

end OAI.NumberTheory.RankCircuits.XL.Auto
