module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Filtration

/-!
# Lifting jets to the normalization of a branch

We will have finite étale T over the fraction field of a normal
local ring A; T spanned (after clearing denominators) by constants
which are integral over A. For any field quotient K of T, let B
be the normalization of A in K; suppose B finite and local.
We show: given n, for any movement of A trivial on sufficiently
high jets and compatible movement of T fixing constants,
there is an induced movement of K, trivial on n-jets of B.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Deep.Jet

open IsLocalRing

/-- Ring endomorphism trivial modulo `m^n`. -/
def PreservesJet {A : Type*} [CommRing A] [IsLocalRing A] (σ : A →+* A) (n : ℕ) : Prop :=
  ∀ x, σ x - x ∈ maximalIdeal A ^ n

lemma PreservesJet.mono {A : Type*} [CommRing A] [IsLocalRing A] {σ : A →+* A}
    {m n : ℕ} (h : PreservesJet σ m) (le : n ≤ m) : PreservesJet σ n :=
  fun x => Ideal.pow_le_pow_right le (h x)

lemma mul_cancel_pow {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (I : Ideal B) {d : B} (hd : d ≠ 0) (n : ℕ) :
    ∃ m : ℕ, ∀ x, x * d ∈ I ^ m → x ∈ I ^ n := by
  obtain ⟨k,hk⟩ := I.exists_pow_inf_eq_pow_smul (Ideal.span {d})
  refine ⟨n+k, fun x hx => ?_⟩
  have h : x * d ∈ I ^ (n+k) • (⊤ : Ideal B) ⊓ Ideal.span {d} :=
    ⟨by rwa [smul_eq_mul, Ideal.mul_top],
     Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)⟩
  rw [hk _ (Nat.le_add_left ..), Nat.add_sub_cancel, smul_eq_mul] at h
  obtain ⟨y,hy,e⟩ := Ideal.mem_mul_span_singleton.mp
    ((Ideal.mul_mono le_rfl inf_le_right) h)
  exact (mul_right_cancel₀ hd e) ▸ hy

variable {A T K : Type*} [CommRing A] [CommRing T] [Field K] [Algebra A K] [Algebra A T]

private lemma common_denom [IsDomain A] (V : Submodule A K)
    (h : ∀ x : K, ∃ d : A, d ≠ 0 ∧ d • x ∈ V)
    (W : Submodule A K) (hw : W.FG) :
    ∃ d : A, d ≠ 0 ∧ ∀ x ∈ W, d • x ∈ V := by
  induction W, hw using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨d,hd,hx⟩ := h x
    refine ⟨d,hd,fun y hy => ?_⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]
    exact V.smul_mem a hx
  | sup _ _ _ _ ih ih' =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨d',hd',h'⟩ := ih'
    refine ⟨d*d', mul_ne_zero hd hd', fun x hx => ?_⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add, mul_smul, mul_smul, smul_comm d d']
    exact V.add_mem (V.smul_mem _ (h _ hy)) (V.smul_mem _ (h' _ hz))

private lemma separator [DiscreteTopology (PrimeSpectrum T)] (π : T →+* K) :
    ∃ x, π x ≠ 0 ∧ ∀ τ : T →+* K, τ x ≠ 0 → RingHom.ker π ≤ RingHom.ker τ := by
  let p (f : T →+* K) : PrimeSpectrum T := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  obtain ⟨_, ⟨x,rfl⟩, hx, hh⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_singleton (p π)) (isOpen_discrete _)
  refine ⟨x, hx, fun τ hτ => ?_⟩
  have eq : p τ = p π := hh (a := p τ) hτ
  change (p π).asIdeal ≤ (p τ).asIdeal
  rw [eq]

variable [IsLocalRing A]

lemma map_mem_pow {B : Type*} [CommRing B] [IsLocalRing B]
    (f : A →+* B) [IsLocalHom f] {n : ℕ} {x} (hx : x ∈ maximalIdeal A ^ n) :
    f x ∈ maximalIdeal B ^ n := by
  apply (Ideal.pow_right_mono (map_maximalIdeal_le f))
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hx

variable [IsLocalRing (integralClosure A K)]
  [IsLocalHom (algebraMap A (integralClosure A K))]

local notation "B" => integralClosure A K

private lemma estimate (π : T →ₐ[A] K)
    (C : Set T) (int : ∀ x ∈ C, π x ∈ B)
    (σ : A →+* A) (τ : T →+* K)
    (comm : ∀ a, τ (algebraMap A T a) = algebraMap A K (σ a))
    (fix : ∀ x ∈ C, τ x = π x)
    (N : ℕ) (jet : PreservesJet σ N)
    (x : T) (hx : x ∈ Submodule.span A C) :
    ∃ b c : B, π x = b ∧ τ x = c ∧ c - b ∈ maximalIdeal B ^ N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact ⟨⟨_, int x hx⟩, ⟨_, int x hx⟩, rfl, fix x hx, by simp⟩
  | zero => exact ⟨0,0,map_zero _,map_zero _,by simp⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨b,c,h,e,m⟩ := ih
    obtain ⟨b',c',h',e',m'⟩ := ih'
    rw [map_add, map_add, h,h',e,e']
    exact ⟨b+b',c+c',rfl,rfl,by rw [add_sub_add_comm]; exact add_mem m m'⟩
  | smul a _ _ ih =>
    obtain ⟨b,c,h,e,m⟩ := ih
    rw [Algebra.smul_def, map_mul, map_mul, π.commutes, comm, h, e]
    refine ⟨algebraMap A B a * b, algebraMap A B (σ a) * c, rfl,rfl, ?_⟩
    rw [← sub_add_sub_cancel _ (algebraMap A B (σ a) * b), ← mul_sub, ← sub_mul, ← map_sub]
    exact add_mem (Ideal.mul_mem_left _ _ m)
      (Ideal.mul_mem_right _ _ (map_mem_pow _ (jet a)))

/-- Lifting movements to a branch. -/
theorem branch [IsDomain A] [Module.Finite A B] [IsNoetherianRing B]
    [DiscreteTopology (PrimeSpectrum T)]
    (π : T →ₐ[A] K) (surj : Function.Surjective π)
    (inj : Function.Injective (algebraMap A K))
    (C : Set T) (int : ∀ x ∈ C, π x ∈ B)
    (span : ∀ x : T, ∃ a : A, a ≠ 0 ∧ a • x ∈ Submodule.span A C)
    (n : ℕ) :
    ∃ N : ℕ, ∀ (σ : A →+* A) (τ : T →+* K),
      (∀ a, τ (algebraMap A T a) = algebraMap A K (σ a)) →
      (∀ x ∈ C, τ x = π x) →
      PreservesJet σ N →
      ∃ ρ : K →+* K, (∀ x, ρ (π x) = τ x) ∧
        ∀ x : B, ∃ y : B, y - x ∈ maximalIdeal B ^ n ∧ ρ x = y := by
  obtain ⟨e,he,sep⟩ := separator π.toRingHom
  obtain ⟨a,ha,hae⟩ := span e
  obtain ⟨b,_,hb,_,_⟩ := estimate π C int (RingHom.id _) π.toRingHom π.commutes
    (fun _ _ => rfl) 0 (fun _ => by simp) (a • e) hae
  obtain ⟨k,hk⟩ : ∃ k : ℕ, b ∉ maximalIdeal B ^ k := by
    by_contra! h
    have hh := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsMaximal.ne_top inferInstance),
        Ideal.mem_bot] at hh
    rw [hh, Algebra.smul_def, map_mul, π.commutes] at hb
    exact mul_ne_zero ((map_ne_zero_iff _ inj).mpr ha) he hb
  let V := (Submodule.span A C).map π.toLinearMap
  have vs (x : K) : ∃ d : A, d ≠ 0 ∧ d • x ∈ V := by
    obtain ⟨z,rfl⟩ := surj x
    obtain ⟨d,hd,hz⟩ := span z
    exact ⟨d,hd,_,hz,map_smul π.toLinearMap d z⟩
  obtain ⟨d,hd,denom⟩ := common_denom V vs (B).toSubmodule
    (Module.Finite.iff_fg.mp (inferInstanceAs (Module.Finite A B)))
  have hd' : algebraMap A B d ≠ 0 := fun h =>
    (map_ne_zero_iff _ inj).mpr hd (congrArg Subtype.val h)
  obtain ⟨m,cancel⟩ := mul_cancel_pow (maximalIdeal B) hd' n
  refine ⟨max k m, fun σ τ comm fix jet => ?_⟩

  -- τ factors through the correct branch.
  have hτ : τ e ≠ 0 := by
    intro he'
    obtain ⟨b',c,hb',hc,h⟩ := estimate π C int σ τ comm fix k (jet.mono (le_max_left ..))
      _ hae
    rw [Algebra.smul_def, map_mul, he', mul_zero] at hc
    rw [show c = 0 from Subtype.ext hc.symm, zero_sub, neg_mem_iff,
        show b' = b from Subtype.ext (hb'.symm.trans hb)] at h
    exact hk h
  let ρ := π.toRingHom.liftOfSurjective surj ⟨τ, sep τ hτ⟩
  have lift (x) : ρ (π x) = τ x := RingHom.liftOfSurjective_comp_apply ..
  have ρa (z) : ρ (algebraMap A K z) = algebraMap A K (σ z) := by
    rw [← π.commutes, lift, comm]
  refine ⟨ρ,lift, fun x => ?_⟩

  -- ρ preserves B.
  let y : B := ⟨ρ x, IsIntegral.map_of_comp_eq σ ρ
    (RingHom.ext fun z => (ρa z).symm) (show IsIntegral A (x : K) from x.2)⟩
  refine ⟨y,cancel _ ?_,rfl⟩

  -- Check the jet estimate after multiplying by a conductor.
  have jm := jet.mono (le_max_right ..)
  obtain ⟨t,ht,eq⟩ := denom x x.2
  change π t = _ at eq
  rw [Algebra.smul_def] at eq
  obtain ⟨b,c,hb,hc,h⟩ := estimate π C int σ τ comm fix m jm _ ht
  rw [eq] at hb
  rw [← lift, eq, map_mul, ρa] at hc
  rw [← show algebraMap A B d * x = b from Subtype.ext hb,
      ← show algebraMap A B (σ d) * y = c from Subtype.ext hc] at h
  have e : (y - x) * algebraMap A B d =
      (algebraMap A B (σ d) * y - algebraMap A B d * x) -
      algebraMap A B (σ d - d) * y := by rw [map_sub]; ring
  rw [e]
  exact sub_mem h (Ideal.mul_mem_right _ _ (map_mem_pow _ (jm d)))

end OAI.NumberTheory.Transcendence.Deep.Jet

namespace OAI.NumberTheory.Transcendence.Deep.Jet

open IsLocalRing
open scoped nonZeroDivisors

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- Integral constants spanning S after allowing powers of q in denominator. -/
structure Spanning (q : A) (C : Set S) : Prop where
  nz : q ≠ 0
  integral : ∀ x ∈ C, IsIntegral A x
  span : ∀ x : S, ∃ n : ℕ, q ^ n • x ∈ Submodule.span A C

/-- A movement preserving the data. -/
structure Movement (q : A) (C : Set S) where
  base : A →+* A
  up : S →+* S
  inj : Function.Injective base
  param : base q = q
  comm (a) : up (algebraMap A S a) = algebraMap A S (base a)
  fixed : ∀ x ∈ C, up x = x

variable {q : A} {C : Set S}

variable {K : Type*} [Field K] [Algebra A K]

local notation "B" => integralClosure A K

/-- Factorization through a horizontal local ring. -/
theorem Spanning.horizontal (h : Spanning q C) (g : S →ₐ[A] K)
    (p : Ideal B) [p.IsPrime] (hp : algebraMap A B q ∉ p) :
    ∃ (j : Localization.AtPrime p →+* K) (f : S →+* Localization.AtPrime p),
      (∀ b : B, j (algebraMap _ _ b) = b) ∧ (∀ x, j (f x) = g x) := by
  have hh (s : p.primeCompl) : IsUnit (algebraMap B K s) :=
    isUnit_iff_ne_zero.mpr fun e => s.prop (by
      rw [show (s : B) = 0 from Subtype.ext e]; exact p.zero_mem)
  let j : Localization.AtPrime p →+* K := IsLocalization.lift hh
  have eq (b : B) : j (algebraMap _ _ b) = b := IsLocalization.lift_eq hh _
  have inj : Function.Injective j :=
    (IsLocalization.lift_injective_iff _).mpr fun x y =>
      (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors).eq_iff.trans
        Subtype.val_injective.eq_iff.symm
  have int (x) (hx : x ∈ Submodule.span A C) : g x ∈ B :=
    (Submodule.span_le.mpr (show C ⊆ (B).toSubmodule.comap g.toLinearMap from
      fun y hy => (h.integral y hy).map g)) hx
  have step (x) : ∃ y, j y = g x := by
    obtain ⟨n, hn⟩ := h.span x
    let b : B := ⟨_, int _ hn⟩
    have un : IsUnit (algebraMap B (Localization.AtPrime p) (algebraMap A B q)) :=
      IsLocalization.map_units _ (⟨_, hp⟩ : p.primeCompl)
    obtain ⟨y, hy⟩ := (un.pow n).dvd (a := algebraMap _ _ b)
    refine ⟨y, ((un.pow n).map j).mul_right_inj.mp ?_⟩
    rw [← map_mul, ← hy, eq, map_pow, eq]
    exact (map_smul g _ _).trans (Algebra.smul_def .. |>.trans (by rw [map_pow]; rfl))
  choose f hf using step
  exact ⟨j, {
      toFun := f
      map_zero' := inj (by simp [hf])
      map_one' := inj (by simp [hf])
      map_mul' := fun _ _ => inj (by simp [hf])
      map_add' := fun _ _ => inj (by simp [hf])
    }, eq, hf⟩

variable [IsDomain A] [IsLocalRing A]
variable {T : Type*} [CommRing T] [Algebra S T] [Algebra A T] [IsScalarTower A S T]
  [IsLocalization (Algebra.algebraMapSubmonoid S A⁰) T]

theorem Spanning.branchLift [DiscreteTopology (PrimeSpectrum T)]
    [IsLocalRing B] [IsLocalHom (algebraMap A B)] [Module.Finite A B] [IsNoetherianRing B]
    (h : Spanning q C) (π : T →ₐ[A] K)
    (surj : Function.Surjective π) (inj : Function.Injective (algebraMap A K))
    (n : ℕ) :
    ∃ N, ∀ m : Movement q C, PreservesJet m.base N →
      ∃ ρ : K →+* K,
        (∀ x, ρ (π (algebraMap S T x)) = π (algebraMap S T (m.up x))) ∧
        ∀ x : B, ∃ y : B, y - x ∈ maximalIdeal B ^ n ∧ ρ x = y := by
  let D := Algebra.algebraMapSubmonoid S A⁰
  let i := IsScalarTower.toAlgHom A S T
  let g := π.comp i
  let C' := i '' C
  have int : ∀ y ∈ C', π y ∈ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h.integral x hx).map g
  have span (x : T) : ∃ a : A, a ≠ 0 ∧ a • x ∈ Submodule.span A C' := by
    obtain ⟨⟨s, _, a, ha, rfl⟩, eq⟩ := IsLocalization.surj D x
    have e : a • x = i s := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A S T, mul_comm]
      exact eq
    obtain ⟨k,hk⟩ := h.span s
    refine ⟨q^k * a, mul_ne_zero (pow_ne_zero _ h.nz) (nonZeroDivisors.ne_zero ha), ?_⟩
    rw [mul_smul, e, ← map_smul]
    rw [show C' = i.toLinearMap '' C from rfl, ← Submodule.map_span]
    exact ⟨_, hk, rfl⟩
  obtain ⟨N,hN⟩ := branch π surj inj C' int span n
  refine ⟨N, fun m hm => ?_⟩
  have un : ∀ s : D, IsUnit (g.toRingHom.comp m.up s) := by
    rintro ⟨_,a,ha,rfl⟩
    change IsUnit (g (m.up (algebraMap A S a)))
    rw [m.comm, g.commutes, isUnit_iff_ne_zero, map_ne_zero_iff _ inj, map_ne_zero_iff _ m.inj]
    exact nonZeroDivisors.ne_zero ha
  let τ : T →+* K := IsLocalization.lift un
  have lift (s : S) : τ (algebraMap _ _ s) = g (m.up s) := IsLocalization.lift_eq un _
  have comm (a : A) : τ (algebraMap _ _ a) = algebraMap _ _ (m.base a) := by
    rw [IsScalarTower.algebraMap_apply A S T, lift, m.comm, g.commutes]
  have fix : ∀ y ∈ C', τ y = π y := by
    rintro _ ⟨x,hx,rfl⟩
    exact (lift x).trans (congrArg g (m.fixed x hx))
  obtain ⟨ρ,hr,jet⟩ := hN _ τ comm fix hm
  exact ⟨ρ,fun x => (hr _).trans (lift x), jet⟩

end OAI.NumberTheory.Transcendence.Deep.Jet

namespace OAI.NumberTheory.Transcendence.Deep.Jet

open scoped TensorProduct

variable (R A L : Type*) [CommRing R] [CommRing A] [CommRing L] [Algebra R A] [Algebra R L]

def constants : Set (A ⊗[R] L) :=
  Algebra.TensorProduct.includeRight '' {x : L | IsIntegral R x}

lemma spanning_constants (F : Type*) [CommRing F] [Algebra R F]
    [Algebra F L] [IsScalarTower R F L] [Algebra.IsIntegral F L]
    (q : R) [IsLocalization.Away q F] (hne : algebraMap R A q ≠ 0) :
    Spanning (algebraMap R A q) (constants R A L) := by
  refine ⟨hne, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ((show IsIntegral R x from hx).map _).tower_top
  intro x
  induction x with
  | add x y hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    refine ⟨m+n, ?_⟩
    rw [pow_add, smul_add, mul_smul, mul_smul, smul_comm _ _ x]
    exact add_mem (Submodule.smul_mem _ _ hm) (Submodule.smul_mem _ _ hn)
  | tmul a x =>
    obtain ⟨⟨_,n,rfl⟩, hn⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (.powers q) x (Algebra.IsIntegral.isIntegral (R := F) x)
    refine ⟨n, ?_⟩
    rw [← map_pow, algebraMap_smul, ← TensorProduct.tmul_smul, show a = a • (1:A) by simp,
      ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hn,rfl⟩)

noncomputable def tensorMovement (q : R) (σ : A →ₐ[R] A) (hσ : Function.Injective σ) :
    Movement (algebraMap R A q) (constants R A L) where
  base := σ.toRingHom
  up := (Algebra.TensorProduct.map σ (AlgHom.id R L)).toRingHom
  inj := hσ
  param := σ.commutes _
  comm a := by
    change Algebra.TensorProduct.map σ (AlgHom.id R L) (a ⊗ₜ 1) = σ a ⊗ₜ 1
    simp
  fixed := by
    rintro _ ⟨x, _, rfl⟩
    change Algebra.TensorProduct.map σ (AlgHom.id R L) (1 ⊗ₜ x) = 1 ⊗ₜ x
    simp

end OAI.NumberTheory.Transcendence.Deep.Jet
