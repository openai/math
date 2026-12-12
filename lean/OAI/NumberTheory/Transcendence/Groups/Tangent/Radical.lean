module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Tactic.Ring

/-!
# Derivations and radicals

In characteristic zero (algebras over ℚ), derivations preserving an ideal
preserve its minimal primes and radical.
-/

public section

variable {A : Type*} [CommRing A] {I p : Ideal A}

theorem Ideal.exists_pow_mul_mem_of_mem_minimalPrimes (hp : p ∈ I.minimalPrimes)
    {x : A} (hx : x ∈ p) :
    ∃ (n : ℕ) (y : A), y ∉ p ∧ x ^ n * y ∈ I := by
  have hpr := hp.1.1
  by_contra h
  let S := Submonoid.powers x ⊔ p.primeCompl
  have hd : Disjoint (I : Set A) S := by
    refine Set.disjoint_left.mpr fun z hz hs => ?_
    obtain ⟨_, ⟨n, rfl⟩, y, hy, rfl⟩ := Submonoid.mem_sup.mp hs
    exact h ⟨n, y, hy, hz⟩
  obtain ⟨q, hq, hi, hdq⟩ := I.exists_le_prime_disjoint S hd
  have hqp : q ≤ p := fun _ hz => by
    by_contra hz'
    exact Set.disjoint_left.mp hdq hz ((show p.primeCompl ≤ S from le_sup_right) hz')
  have hpq : p ≤ q := hp.2 ⟨hq, hi⟩ hqp
  exact Set.disjoint_left.mp hdq (hpq hx) ((show Submonoid.powers x ≤ S from le_sup_left)
    (Submonoid.mem_powers x))

namespace Derivation

variable {R : Type*} [CommSemiring R] [Algebra R A]

theorem mapsTo_minimalPrime_of_charZero (D : Derivation R A A) (h : Set.MapsTo D I I)
    (hp : p ∈ I.minimalPrimes) (hc : ∀ n : ℕ, n ≠ 0 → (n : A) ∉ p) :
    Set.MapsTo D p p := by
  intro x hx
  obtain ⟨n, y, hy, he⟩ := Ideal.exists_pow_mul_mem_of_mem_minimalPrimes hp hx
  induction n generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at he
    exact (hy (hp.1.2 he)).elim
  | succ n ih =>
    by_contra hn
    let z := (↑(n+1 : ℕ) : A) * D x * y + x * D y
    have hz : z ∉ p := by
      intro hz
      have hm := p.sub_mem hz (p.mul_mem_right (D y) hx)
      unfold z at hm
      rw [add_sub_cancel_right] at hm
      have hm' := (hp.1.1.mem_or_mem hm).resolve_right hy
      exact hn ((hp.1.1.mem_or_mem hm').resolve_left (hc _ (Nat.succ_ne_zero n)))
    refine hn (ih z hz ?_)
    have hD : _ ∈ I := h he
    rw [D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul, Nat.add_sub_cancel] at hD
    unfold z
    convert hD using 1
    ring

variable [Algebra ℚ A]

theorem mapsTo_minimalPrime (D : Derivation R A A) (h : Set.MapsTo D I I)
    (hp : p ∈ I.minimalPrimes) : Set.MapsTo D p p := by
  apply D.mapsTo_minimalPrime_of_charZero h hp
  intro n hn hm
  have hu := (isUnit_iff_ne_zero.mpr ((Nat.cast_ne_zero (R := ℚ)).mpr hn)).map (algebraMap ℚ A)
  rw [_root_.map_natCast] at hu
  exact hp.1.1.ne_top (p.eq_top_of_isUnit_mem hm hu)

theorem mapsTo_radical (D : Derivation R A A) (h : Set.MapsTo D I I) :
    Set.MapsTo D I.radical I.radical := by
  rw [← Ideal.sInf_minimalPrimes]
  intro x hx
  exact Ideal.mem_sInf.mpr fun p hp =>
    D.mapsTo_minimalPrime h hp (Ideal.mem_sInf.mp hx hp)

theorem mapsTo_of_minimalPrime (D : Derivation R A A)
    (hp : p ∈ minimalPrimes A) : Set.MapsTo D p p :=
  D.mapsTo_minimalPrime (I := ⊥) (by rintro x (hx : x = 0); rw [hx, map_zero]; exact rfl) hp

theorem mapsTo_nilradical (D : Derivation R A A) :
    Set.MapsTo D ((⊥ : Ideal A).radical) ((⊥ : Ideal A).radical) :=
  D.mapsTo_radical (I := ⊥) (by rintro x (hx : x = 0); rw [hx, map_zero]; exact rfl)

end Derivation
