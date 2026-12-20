module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Guard

/-!
# The two parameters of the level and a field of constants

A page consists of a tame level (always including our pedestal), a
depth giving the q-power part, and a field of constants (terrace)
containing full roots of unity of this level. Its function field is
the corresponding fiber inside X. Pages are directed and exhaustive.

We also consider the minimal constants, namely snow with just the
necessary roots of unity. The geometry there will be especially nice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

/-- Our choice of pedestal. -/
def plinth (q : Primes) : ℕ := if q.val = 3 then 4 else 3

lemma pedestal (q) : Pedestal (plinth q) := by
  unfold plinth
  split
  · exact .inr rfl
  exact .inl rfl

lemma tame_plinth (q : Primes) : ¬ q.val ∣ plinth q := by
  unfold plinth
  split
  next e => rw [e]; decide
  next e => exact fun d => e ((Nat.prime_dvd_prime_iff_eq q.2 (by decide)).mp d)

lemma away_ne {n} (h : ¬ q.val ∣ n) : n ≠ 0 :=
  fun e => h (e ▸ dvd_zero _)

instance (q) : NeZero (plinth q) := ⟨away_ne (tame_plinth q)⟩

lemma zeta_primitive (n) [NeZero n] : IsPrimitiveRoot (arch (zeta n)) n :=
  (primitive_zeta (NeZero.ne n)).map_of_injective arch.injective

lemma roots_away {n} (h : ¬ q.val ∣ n) : HasRoots (snow q) n := by
  have : NeZero n := ⟨away_ne h⟩
  refine HasRoots.of_primitive (zeta_primitive n) ?_
  rw [← pour_via q]
  refine pour_mem_snow q fun _ hg => inertia_root q hg ?_ h
  rw [← map_pow,(primitive_zeta (away_ne h)).pow_eq_one, map_one]

lemma roots_mul {K : Subfield ℂ} {m n : ℕ}
    (hm : HasRoots K m) (hn : HasRoots K n) (h : m.Coprime n) : HasRoots K (m*n) := by
  intro x hx
  by_cases x0 : x = 0
  · simp [x0]
  have a : x ^ m ∈ K := hn _ (by rwa [← pow_mul])
  have b : x ^ n ∈ K := hm _ (by rwa [← pow_mul,mul_comm])
  have e := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one, Nat.cast_one] at e
  rw [← zpow_one x,e,zpow_add₀ x0,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
  exact mul_mem (zpow_mem a _) (zpow_mem b _)

def frostK (q : Primes) (n : ℕ) :=
  snow q ⊔ Subfield.closure {arch (zeta (q.val ^ n))}

lemma snow_frostK (q n) : snow q ≤ frostK q n := le_sup_left

lemma frost_roots (q : Primes) (n) : HasRoots (frostK q n) (q.val ^ n) :=
  HasRoots.of_primitive (zeta_primitive _)
    (Subfield.closure_le.mp le_sup_right (Set.mem_singleton _))

lemma frost_stable (q n τ) :
    ∀ c ∈ frostK q n, rise q τ c ∈ frostK q n :=
  Terrace.inert_adjoin _ (by
    rintro _ rfl
    exact frost_roots _ _ _ (by rw [← map_pow,(zeta_primitive _).pow_eq_one,map_one]))

/-- Minimal terrace for depth n. -/
def frost (q) (n : ℕ) : Terrace q where
  K := frostK q n
  small := ⟨_,Set.finite_singleton _,rfl⟩
  inert _ := frost_stable _ _ _

lemma frost_le {n} {A : Terrace q} (h : HasRoots A.K (q.val ^ n)) :
    frost q n ≤ A :=
  show frostK q n ≤ A.K from
    sup_le A.snow_le (Subfield.closure_le.mpr
      (Set.singleton_subset_iff.mpr (h _ (zeta_primitive _).pow_eq_one)))

lemma frost_mono {m n} (h : m ≤ n) : frost q m ≤ frost q n :=
  frost_le ((frost_roots _ _).of_dvd (pow_dvd_pow _ h))

lemma frost_zero (q) : (frost q 0).K = snow q := by
  apply le_antisymm _ (frost q 0).snow_le
  refine sup_le le_rfl (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_))
  rw [pow_zero]
  have h := (zeta_primitive 1).pow_eq_one
  rw [pow_one] at h
  exact show arch (zeta 1) ∈ snow q by rw [h]; exact one_mem _

instance (q) : Nonempty (Terrace q) := ⟨frost q 0⟩

structure Page (q : Primes) extends Terrace q where
  N : ℕ
  tame : ¬ q.val ∣ N
  step : plinth q ∣ N
  n : ℕ
  ground : frost q n ≤ toTerrace

namespace Page

variable (A : Page q)

/-- Combined level. -/
def M := A.N * q.val ^ A.n

lemma M_eq : A.M = A.N * q.val ^ A.n := rfl

instance : NeZero A.N := ⟨away_ne A.tame⟩
instance : NeZero A.M := by unfold M; infer_instance

lemma N_dvd : A.N ∣ A.M := dvd_mul_right ..
lemma depth_dvd : q.val ^ A.n ∣ A.M := dvd_mul_left ..
lemma plinth_dvd : plinth q ∣ A.M := A.step.trans A.N_dvd

lemma large : 3 ≤ A.M :=
  (pedestal q).large.trans (Nat.le_of_dvd (NeZero.pos _) A.plinth_dvd)

lemma coprime : q.val.Coprime A.N := q.2.coprime_iff_not_dvd.mpr A.tame

lemma roots : HasRoots A.K A.M :=
  roots_mul ((roots_away A.tame).mono A.snow_le)
    ((frost_roots _ _).mono (Terrace.mono A.ground))
    (A.coprime.pow_left _).symm

lemma roots_plinth : HasRoots A.K (plinth q) :=
  A.roots.of_dvd A.plinth_dvd

lemma depth (k : ℕ) : q.val ^ k ∣ A.M ↔ k ≤ A.n := by
  rw [M_eq,(A.coprime.pow_left _).dvd_mul_left,
    Nat.pow_dvd_pow_iff_le_right q.2.one_lt]

instance : Preorder (Page q) where
  le a b := a.M ∣ b.M ∧ a.toTerrace ≤ b.toTerrace
  le_refl _ := ⟨dvd_rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

lemma mono_n {A B : Page q} (h : A ≤ B) : A.n ≤ B.n :=
  (B.depth _).mp (A.depth_dvd.trans h.1)

lemma cofinal (q) (m : ℕ) (hm : m ≠ 0) (T : Terrace q) :
    ∃ A : Page q, m ∣ A.M ∧ T ≤ A.toTerrace := by
  obtain ⟨n,d,h,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ q.2.ne_one
  obtain ⟨K,t,f⟩ := exists_ge_ge T (frost q n)
  refine ⟨⟨K,plinth q * d,?_,dvd_mul_right ..,n,f⟩,?_,t⟩
  · rw [q.2.dvd_mul]
    exact not_or.mpr ⟨tame_plinth q,h⟩
  rw [M_eq, mul_comm _ d]
  exact mul_dvd_mul (dvd_mul_left ..) dvd_rfl

instance : IsDirectedOrder (Page q) where
  directed a b := by
    obtain ⟨T,s,t⟩ := exists_ge_ge a.toTerrace b.toTerrace
    obtain ⟨c,d,u⟩ := cofinal q (a.M*b.M) (NeZero.ne _) T
    exact ⟨c,⟨(dvd_mul_right ..).trans d,s.trans u⟩,(dvd_mul_left ..).trans d,t.trans u⟩

/-- A smallest page at depth n. -/
def first (q) (n : ℕ) : Page q :=
  ⟨frost q n,_,tame_plinth q,dvd_rfl,n,le_rfl⟩

instance : Nonempty (Page q) := ⟨first q 0⟩

lemma first_le {k} (h : k ≤ A.n) : first q k ≤ A :=
  ⟨mul_dvd_mul A.step (pow_dvd_pow _ h),(frost_mono h).trans A.ground⟩

def Minimal := A.toTerrace ≤ frost q A.n

lemma minK (h : A.Minimal) : A.K = frostK q A.n :=
  le_antisymm (Terrace.mono h) (Terrace.mono A.ground)

/-- Drop to minimal constants. -/
def bottom : Page q :=
  ⟨frost q A.n,A.N,A.tame,A.step,A.n,le_rfl⟩

lemma bottom_min : A.bottom.Minimal := le_rfl
lemma bottom_le : A.bottom ≤ A := ⟨dvd_rfl,A.ground⟩

/-- Keep constants, but drop the level to the tame part. -/
def plain : Page q :=
  ⟨A.toTerrace,A.N,A.tame,A.step,0,(frost_mono (Nat.zero_le A.n)).trans A.ground⟩

lemma plain_M : A.plain.M = A.N := by simp [plain,M_eq]
lemma plain_zero : A.plain.n = 0 := rfl
lemma plain_le : A.plain ≤ A := ⟨A.plain_M.symm ▸ A.N_dvd,le_rfl⟩

/-- Function field. -/
def F : Span X := stopDelta <| subfield (fiber A.M A.K)

lemma mem_F {x} : x ∈ A.F ↔ x ∈ fiber A.M A.K := by
  rw [F,stopDelta_eq,mem_subfield]

lemma level {x} (h : x ∈ A.F) : x ∈ Analytic.full A.M := (A.mem_F.mp h).1

lemma coeff {x} (h : x ∈ A.F) : x ∈ based A.K := (A.mem_F.mp h).2

lemma safe : Safe A.F := by
  rw [F,stopDelta_eq]; exact safe_subfield _

lemma const_mem {c} (h : c ∈ A.K) : constX c ∈ A.F :=
  A.mem_F.mpr (constX_mem_fiber.mpr h)

lemma C_le : A.C ≤ A.F := by
  intro x hx
  obtain ⟨c,hc,rfl⟩ := A.mem_C.mp hx
  exact A.const_mem hc

lemma zf : A.z ∈ A.F := A.C_le A.zc

lemma mono {A B : Page q} (h : A ≤ B) : A.F ≤ B.F :=
  fun _ hx => B.mem_F.mpr (fiber_mono h.1 (Terrace.mono h.2) (A.mem_F.mp hx))

variable [FiberAPI]

lemma O_le : A.O ≤ A.F := A.integers.le.trans A.C_le

lemma cover (q) (x : X) : ∃ A : Page q, x ∈ A.F := by
  obtain ⟨T,t⟩ := Terrace.based_some q x
  obtain ⟨m,n,h⟩ := full_cover x
  obtain ⟨A,d,u⟩ := cofinal q m n.ne' T
  exact ⟨A,A.mem_F.mpr (fiber_mono d (Terrace.mono u) ⟨h,t⟩)⟩

lemma eventual (q) (x : X) : ∀ᶠ A : Page q in Filter.atTop, x ∈ A.F := by
  obtain ⟨A,h⟩ := cover q x
  exact (Filter.eventually_ge_atTop A).mono (fun _ e => mono e h)

lemma keep {a : CX} (g : a.ga ∈ Set.range ig)
    (k : ∀ c ∈ A.K, a.base c ∈ A.K) {x} (h : x ∈ A.F) :
    a • x ∈ A.F := A.mem_F.mpr (smul_fiber A.roots g k (A.mem_F.mp h))

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
