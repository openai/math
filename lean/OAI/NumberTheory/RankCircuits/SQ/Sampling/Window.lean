module

public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Principal
public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Panel
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Algebra.Group.Pi.Units

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Square NumberField Real Module
open scoped Classical

private theorem quot_principal {R : Type} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (h : I ≠ 0) : IsPrincipalIdealRing (R ⧸ I) := by
  constructor
  intro J
  have le : I ≤ Ideal.comap (Ideal.Quotient.mk I) J :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_quotient_self]; exact bot_le)
  obtain ⟨a,ha⟩ := IsDedekindDomain.exists_sup_span_eq le h
  refine ⟨Ideal.Quotient.mk I a, ?_⟩
  rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective J, ← ha,
    Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton]

variable (K : Type) [Field K] [NumberField K] {I : Type} [Finite I]

omit [NumberField K] in
private theorem nut {a N : ℕ} (h : Nat.Coprime a N) :
    IsUnit (a : Trunc K N) := by
  have c : IsCoprime (a : Trunc K N) (N : Trunc K N) := by
    simpa using h.isCoprime.map (Int.castRingHom (Trunc K N))
  have z : (N : Trunc K N) = 0 := by simpa using trunc_zero K N
  exact isCoprime_zero_right.mp (z ▸ c)

private theorem card_window {k : ℕ} {N : I → ℕ} (z : ∀ i, 0 < N i)
    (bound : ∀ i, Nat.card I * (finrank ℚ K * log (N i)) ≤ (2:ℝ)^k * log 2) :
    Nat.card (∀ i, Trunc K (N i)) ≤ 2 ^ (2 ^ k) := by
  let := Fintype.ofFinite I
  let (i : I) := finite_trunc K (z i)
  refine (Nat.cast_le (α := ℝ)).mp ?_
  rw [← log_le_log_iff (by exact_mod_cast Nat.card_pos) (by positivity), Nat.card_pi]
  have card (i) : Nat.card (Trunc K (N i)) = N i ^ finrank ℚ K := by
    rw [← RingOfIntegers.rank]
    exact Ideal.absNorm_span_natCast (N i)
  simp_rw [card, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
  rw [log_prod (by intro i _; specialize z i; positivity)]
  simp_rw [log_pow, Nat.cast_pow, Nat.cast_ofNat]
  cases isEmpty_or_nonempty I
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (by positivity) (log_nonneg (by norm_num))
  refine le_of_mul_le_mul_left ?_ (show 0 < (Nat.card I : ℝ) by exact_mod_cast Nat.card_pos)
  rw [Finset.mul_sum]
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i

theorem window (b : Kit K) {k : ℕ} {N : I → ℕ} (z : ∀ i, 0 < N i)
    (bound : ∀ i, Nat.card I * (finrank ℚ K * log (N i)) ≤ (2:ℝ)^k * log 2)
    (clean : ∀ i a, 0 < a → a < 2*(8*k)+4 → Nat.Coprime a (N i)) :
    ∃ p : Surface, ∃ f : p.R → I → K, p.colors.length = 8*k ∧
      Full (p.colors.map Units.val) ∧
      (∀ a : ℕ, 0 < a → a < 2*p.colors.length + 4 → IsUnit (a : p.R)) ∧
      (∀ a i, IsIntegral ℤ (f a i)) ∧
      (∀ a i, house (f a i) ≤ log (finrank ℚ K) + b.cost + log (N i)) ∧
      (∀ i, Agrees K (N i) (f 1 i) 1) ∧
      (∀ a d i, Agrees K (N i) (f (a+d) i) (f a i + f d i)) ∧
      (∀ a d i, Agrees K (N i) (f (a*d) i) (f a i * f d i)) ∧
      (∀ x : K, IsIntegral ℤ x → ∃ a, ∀ i, Agrees K (N i) x (f a i)) := by
  let (i : I) := finite_trunc K (z i)
  let R := ∀ i, Trunc K (N i)
  have u (a : ℕ) (h : 0 < a) (g : a < 2*(8*k)+4) : IsUnit (a : R) := by
    refine Pi.isUnit_iff.mpr fun i => ?_
    simpa [R] using nut K (clean i a h g)
  have two : IsUnit (2 : R) := by simpa using u 2 (by decide) (by omega)
  have : IsPrincipalIdealRing R := by
    refine isPrincipalIdealRing_pi_iff.mpr fun i => quot_principal ?_
    change (Ideal.span {_} : Ideal (𝓞 K)) ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast (z i).ne'
  obtain ⟨l,len,all⟩ := unit_full two k (card_window K z bound)
  choose w e fee using fun (a : R) i => trunc_lift K b (z i) (a i)
  refine ⟨⟨R,l⟩, fun a i => w a i, len, all, ?_, fun a i => (w a i).2, fee, fun i => ?_,
    fun (a d : R) i => ?_, fun (a d : R) i => ?_, ?_⟩
  · simpa only [len] using u
  · apply agrees_quo (y := 1)
    rw [map_one,e]; rfl
  · apply agrees_quo (y := w a i + w d i)
    rw [map_add,e,e,e]; rfl
  · apply agrees_quo (y := w a i * w d i)
    rw [map_mul,e,e,e]; rfl
  · intro x hx
    let v : 𝓞 K := ⟨x,hx⟩
    exact ⟨fun i => trunc K (N i) v, fun i => agrees_quo K (x := v) (e (fun j => trunc K (N j) v) i).symm⟩

end OAI.NumberTheory.RankCircuits.SQ.Sampling
