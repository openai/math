module

public import OAI.NumberTheory.RankCircuits.Place.Residue
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Data.ZMod.QuotientRing

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

abbrev padTwist (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p := v.comp σ

abbrev padInertia (v : FinEmb K p) : Subgroup Gal(K/ℚ) :=
  Ideal.inertia _ (padCenter v)

abbrev padE (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).ramificationIdxIn (𝓞 K)
abbrev padF (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).inertiaDegIn (𝓞 K)

lemma padBase_card (p : Nat.Primes) : Nat.card (ℤ ⧸ padBase p) = p.val :=
  (Nat.card_congr (Int.quotientSpanNatEquivZMod p.val).toEquiv).trans (by simp [Nat.card_eq_fintype_card])


lemma padAV_smul_pow (v : FinEmb K p) (σ : Gal(K/ℚ)) (n : ℕ) (hn : n ≠ 0) :
    (∀ x : 𝓞 K, σ • x - x^n ∈ padCenter v) ↔ (∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ n‖ < 1) := by
  simp only [mem_padCenter]
  change (∀ x : 𝓞 K, ‖v (σ x - (x:K)^n)‖ < 1) ↔ _
  simp only [map_sub, map_pow]
  constructor
  · intro h; exact padCongr_ext (w := padTwist v σ) hn h
  · intro h x; exact h x (finEmb_norm_le_one ..)

lemma mem_padInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ padInertia v ↔ IsInertia v σ := by
  change (∀ x : 𝓞 K, σ • x - x ∈ padCenter v) ↔ _
  unfold IsInertia
  simpa only [pow_one] using padAV_smul_pow v σ 1 one_ne_zero


lemma pad_isFrob (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    IsFrobenius v σ ↔ IsArithFrobAt ℤ σ (padCenter v) := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [← Ideal.over_def _ (padBase p), padBase_card]
  exact (padAV_smul_pow v σ _ p.prop.ne_zero).symm

scoped instance (v : FinEmb K p) : Finite (𝓞 K ⧸ padCenter v) :=
  Ring.HasFiniteQuotients.finiteQuotient (padCenter_ne v)

lemma IsFrobenius.av {v : FinEmb K p} {σ} (h : IsFrobenius v σ) :
    padAV (padTwist v σ) = padAV v :=
  padCongr_norm p.prop.ne_zero fun x => h _ (finEmb_norm_le_one v x)

variable [IsGalois ℚ K]

lemma card_padInertia (v : FinEmb K p) : Nat.card (padInertia v) = padE K p :=
  Ideal.card_inertia_eq_ramificationIdxIn _ _


lemma unram_iff_padE : Unram K p ↔ padE K p = 1 := by
  rw [Unram, not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp p.prop),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  change (∀ P : Ideal (𝓞 K), ∀ [P.IsPrime], P.LiesOver (padBase p) → _) ↔ _
  constructor
  · intro h
    obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
    exact (Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ)).trans
      (h _ inferInstance)
  · intro h P _ _
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) P Gal(K/ℚ)]; exact h

lemma unram_iff_inertia (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1 := by
  rw [unram_iff_padE, ← card_padInertia v, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  simp only [mem_padInertia]

lemma pad_frob_spec (v : FinEmb K p) : IsFrobenius v (frobeniusAt v) := by
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) (padCenter v)
  exact Classical.epsilon_spec ⟨σ,(pad_isFrob ..).mpr hσ⟩


lemma pad_frob_unique (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v := by
  rw [← mul_inv_eq_one]
  apply (unram_iff_inertia v).mp h
  apply (mem_padInertia ..).mp
  exact IsArithFrobAt.mul_inv_mem_inertia ((pad_isFrob ..).mp hσ)
    ((pad_isFrob ..).mp (pad_frob_spec v))



lemma pad_frob_iter (v : FinEmb K p) (n : ℕ) (x : 𝓞 K) :
    Ideal.Quotient.mk (padCenter v) (frobeniusAt v ^ n • x) =
      Ideal.Quotient.mk (padCenter v) x ^ p.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (frobeniusAt v), mul_smul, pow_succ, pow_mul, ← ih, ← map_pow,
      Ideal.Quotient.eq]
    exact (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) _



lemma padF_pos : 0 < padF K p := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))

lemma padE_pos : 0 < padE K p := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
  rw [← card_padInertia v]
  exact Nat.card_pos

lemma padCenter_card (v : FinEmb K p) :
    Nat.card (𝓞 K ⧸ padCenter v) = p.val ^ padF K p := by
  unfold padF
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ (padCenter v) Gal(K/ℚ), ← padBase_card p]
  exact (Ideal.cardQuot_pow_inertiaDeg (padBase p) (padCenter v)).symm

open Polynomial

lemma powFixed_bound {R : Type*} [Field R] (q : ℕ) (hq : 1 < q)
    (h : ∀ x : R, x^q=x) : Finite R ∧ Nat.card R ≤ q := by
  classical
  let f : R[X] := X^q-X
  have hcover (x : R) : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero R hq)]
    simp [IsRoot.def,h]
  let : Fintype R := ⟨_,hcover⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Multiset.toFinset_card_le _) ((card_roots' f).trans
    (FiniteField.X_pow_card_sub_X_natDegree_eq R hq).le)


lemma Unram.orderOf_frobeniusAt (h : Unram K p) (v : FinEmb K p) :
    orderOf (frobeniusAt v) = padF K p := by
  let := Ideal.Quotient.field (padCenter v)
  apply le_antisymm
  · apply orderOf_le_of_pow_eq_one padF_pos
    apply (unram_iff_inertia v).mp h
    apply (mem_padInertia ..).mp
    intro x
    change _ ∈ padCenter v
    rw [← Ideal.Quotient.eq, pad_frob_iter, ← padCenter_card v]
    let := Fintype.ofFinite (𝓞 K ⧸ padCenter v)
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  · rw [← Nat.pow_le_pow_iff_right p.prop.one_lt, ← padCenter_card v]
    refine (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt (orderOf_pos _).ne') ?_).2
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← pad_frob_iter, pow_orderOf_eq_one, one_smul]

end OAI.NumberTheory.RankCircuits
