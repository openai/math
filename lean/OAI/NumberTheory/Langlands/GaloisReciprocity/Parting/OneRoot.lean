module

public import OAI.NumberTheory.Langlands.GaloisBasic

import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
If each automorphism fixes a 2m-th root, there is an m-th root.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

section MinusOne

open Subgroup QuotientGroup

private theorem neg_one_pow_cases {m : ℕ} {x : (ZMod m)ˣ}
    (hx : x ∈ zpowers (-1)) : x = 1 ∨ x = -1 := by
  obtain ⟨k, rfl⟩ := hx
  exact (Int.even_or_odd k).imp Even.neg_one_zpow Odd.neg_one_zpow

private theorem cyclic_two_quotient (k : ℕ) :
    IsCyclic ((ZMod (2 ^ (k + 2)))ˣ ⧸ zpowers (-1)) := by
  let f : ZMod (2 ^ (k + 2)) →+* ZMod 4 :=
    ZMod.castHom (show 2 ^ 2 ∣ 2 ^ (k + 2) from pow_dvd_pow _ (by omega)) _
  have hne : (-1 : (ZMod (2 ^ (k + 2)))ˣ) ≠ 1 := by
    intro h
    have H := congrArg (fun x : (ZMod (2 ^ (k + 2)))ˣ ↦ f x) h
    simp only [Units.val_neg, Units.val_one, map_neg, map_one] at H
    exact (by decide : (-1 : ZMod 4) ≠ 1) H
  have card : Nat.card ((ZMod (2 ^ (k + 2)))ˣ ⧸ zpowers (-1)) = 2 ^ k := by
    have hn := index_mul_card (zpowers (-1 : (ZMod (2 ^ (k + 2)))ˣ))
    rw [Nat.card_eq_fintype_card (α := (ZMod (2 ^ (k + 2)))ˣ),
        ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two,
        Nat.card_zpowers, orderOf_eq_prime (p := 2) (by simp) hne,
        index_eq_card] at hn
    apply mul_right_cancel₀ (by decide : (2 : ℕ) ≠ 0)
    rw [hn, pow_succ]
    simp
  have finite : IsOfFinOrder (5 : ZMod (2 ^ (k + 2))) :=
    orderOf_pos_iff.mp (by rw [ZMod.orderOf_five]; positivity)
  obtain ⟨g, hg⟩ := finite.isUnit
  have ord : orderOf g = 2 ^ k := by rw [← orderOf_units, hg, ZMod.orderOf_five]
  rw [isCyclic_iff_exists_orderOf_eq_natCard, card]
  refine ⟨mk' _ g, dvd_antisymm (by rw [← ord]; apply orderOf_map_dvd) ?_⟩
  suffices ∀ n : ℕ, (mk' (zpowers (-1)) g) ^ n = 1 → 2 ^ k ∣ n from this _ (pow_orderOf_eq_one _)
  intro n h
  rw [← map_pow] at h
  rcases neg_one_pow_cases ((eq_one_iff _).mp h) with h | h
  · rw [← ord]
    exact orderOf_dvd_of_pow_eq_one h
  have H := congrArg (fun x : (ZMod (2 ^ (k + 2)))ˣ ↦ f x) h
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hg, map_pow,
    map_ofNat, map_neg, map_one, show (5 : ZMod 4) = 1 by decide, one_pow] at H
  exact absurd H (by decide)

private theorem cyclic_two (k : ℕ) (H : Subgroup (ZMod (2 ^ k))ˣ) :
    IsCyclic H ∨ -1 ∈ H := by
  by_cases h : k ≤ 2
  · have := (ZMod.isCyclic_units_two_pow_iff _).mpr h
    exact .inl inferInstance
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  by_cases h : -1 ∈ H
  · exact .inr h
  left
  have := cyclic_two_quotient k
  apply isCyclic_of_injective ((mk' (zpowers (-1))).comp H.subtype)
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  rcases neg_one_pow_cases ((eq_one_iff x.val).mp hx) with he | he
  · exact Subtype.ext he
  · exact (h (he ▸ x.property)).elim

end MinusOne

variable {F : Type} [Field F] [CharZero F]
local notation "ι" => algebraMap F (AlgClosure F)

private theorem character (F : Type) [Field F] [CharZero F] (n : ℕ) [NeZero n] :
    ∃ χ : AbsGal F →* (ZMod n)ˣ, ∀ (σ : AbsGal F) (z : AlgClosure F), z ^ n = 1 →
      σ z = z ^ (χ σ : ZMod n).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure F) n
  refine ⟨(modularCyclotomicCharacter _ hζ.card_rootsOfUnity).comp
    ⟨⟨fun σ ↦ σ.toRingEquiv, rfl⟩, fun _ _ ↦ rfl⟩, fun σ z hz ↦ ?_⟩
  have hn : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hz
    exact zero_ne_one hz
  exact modularCyclotomicCharacter.spec _ hζ.card_rootsOfUnity σ.toRingEquiv
    ((mem_rootsOfUnity' n (Units.mk0 z hn)).mpr hz)

private def LocallyFixed (a : F) (n : ℕ) : Prop :=
  ∀ σ : AbsGal F, ∃ r, r ^ n = ι a ∧ σ r = r

variable {a : F} (ha : a ≠ 0) {n : ℕ} [NeZero n]
  (localFix : LocallyFixed a n)
  {χ : AbsGal F →* (ZMod n)ˣ}
  (hχ : ∀ (σ : AbsGal F) (z : AlgClosure F), z ^ n = 1 → σ z = z ^ (χ σ : ZMod n).val)

omit [CharZero F] in
include ha in
private theorem root_ne {r : AlgClosure F} (hr : r ^ n = ι a) : r ≠ 0 := by
  rintro rfl
  exact ((map_ne_zero _).mpr ha) (hr.symm.trans (zero_pow (NeZero.ne _)))

section
omit [CharZero F]
include ha localFix hχ

/-- Each automorphism acts on the roots through its image in (ℤ/n)×. -/
private theorem through {σ τ : AbsGal F} (h : χ σ = χ τ) {r : AlgClosure F}
    (hr : r ^ n = ι a) : σ r = τ r := by
  obtain ⟨b, hb, he⟩ := localFix (σ⁻¹ * τ)
  have he' : τ b = σ b := by
    change σ.symm (τ b) = b at he
    rw [← σ.apply_symm_apply (τ b), he]
  have hμ : (r / b) ^ n = 1 := by rw [div_pow, hr, hb, div_self ((map_ne_zero _).mpr ha)]
  have hm : σ (r / b) = τ (r / b) := by rw [hχ σ _ hμ, hχ τ _ hμ, h]
  rw [map_div₀, map_div₀, he'] at hm
  exact (div_left_inj' ((map_ne_zero _).mpr (root_ne ha hb))).mp hm

private theorem cyclic [IsCyclic χ.range] :
    ∃ r, r ^ n = ι a ∧ ∀ σ : AbsGal F, σ r = r := by
  obtain ⟨⟨_, τ, rfl⟩, h⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨r, hr, he⟩ := localFix τ
  refine ⟨r, hr, fun σ ↦ ?_⟩
  obtain ⟨k, hk⟩ := h (χ.rangeRestrict σ)
  have hm : χ σ = χ (τ ^ k) := by rw [map_zpow]; exact congrArg Subtype.val hk.symm
  rw [through ha localFix hχ hm hr]
  exact (MulAction.stabilizer (AbsGal F) r).zpow_mem he k

/-- Noncyclic 2-part: lift of -1 fixes a root; ratios are then 2-torsion. -/
private theorem minus_one (hm : (-1) ∈ χ.range) :
    ∃ r, r ^ n = ι a ∧ ∀ σ : AbsGal F, σ (r ^ 2) = r ^ 2 := by
  obtain ⟨τ, hτ⟩ := hm
  obtain ⟨r, hr, he⟩ := localFix τ
  refine ⟨r, hr, fun σ ↦ ?_⟩
  have comm : τ (σ r) = σ r := calc
    τ (σ r) = σ (τ r) := through ha localFix hχ
      (show χ (τ * σ) = χ (σ * τ) by rw [map_mul, map_mul, mul_comm]) hr
    _ = σ r := congrArg _ he
  have μ : (σ r / r) ^ n = 1 := by
    rw [div_pow, ← map_pow, hr, σ.commutes, div_self ((map_ne_zero _).mpr ha)]
  have ratio := hχ τ _ μ
  rw [map_div₀, comm, he, hτ, Units.val_neg, Units.val_one] at ratio
  have hn : (-1 : ZMod n).val + 1 = n := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => rw [ZMod.val_neg_one]
  rw [map_pow]
  apply (div_eq_one_iff_eq (pow_ne_zero 2 (root_ne ha hr))).mp
  rw [← div_pow, sq]
  nth_rw 1 [ratio]
  rw [← pow_succ, hn, μ]

end

omit [CharZero F] in
private theorem LocallyFixed.factor {m n : ℕ} (h : LocallyFixed a (m * n)) :
    LocallyFixed a m := by
  intro σ
  obtain ⟨r, hr, he⟩ := h σ
  exact ⟨r ^ n, by rw [← pow_mul, mul_comm, hr], by rw [map_pow, he]⟩

omit [CharZero F] in
private theorem swap (x : AlgClosure F) (k : ℤ) (n : ℕ) :
    (x ^ k) ^ n = (x ^ n) ^ k := by rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]

include ha in
private theorem local_ind (n : ℕ) (h : LocallyFixed a n) :
    ∃ r, r ^ n = ι a ∧ ∀ σ : AbsGal F, σ (r ^ 2) = r ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    obtain ⟨r, hr, _⟩ := h 1
    exact ⟨1, (pow_zero _).trans ((pow_zero r).symm.trans hr), by simp⟩
  | one =>
    exact ⟨ι a, pow_one _, fun σ ↦ by rw [map_pow, σ.commutes]⟩
  | prime_pow p k hp _ =>
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨χ, hχ⟩ := character F (p ^ k)
    have hc : IsCyclic χ.range ∨ -1 ∈ χ.range := by
      by_cases e : p = 2
      · subst p
        exact cyclic_two _ _
      have := ZMod.isCyclic_units_of_prime_pow p hp e k
      exact .inl inferInstance
    rcases hc with hc | hc
    · obtain ⟨r, hr, he⟩ := cyclic ha h hχ
      exact ⟨r, hr, fun σ ↦ by rw [map_pow, he]⟩
    · exact minus_one ha h hχ hc
  | coprime m n _ _ hmn ihm ihn =>
    obtain ⟨r, hr, he⟩ := ihm h.factor
    obtain ⟨s, hs, he'⟩ := ihn ((mul_comm m n ▸ h : LocallyFixed a (n * m)).factor)
    obtain ⟨u, v, e⟩ := hmn.isCoprime
    refine ⟨s ^ u * r ^ v, ?_, fun σ ↦ ?_⟩
    · rw [mul_pow, swap, swap r, pow_mul' s, pow_mul r, hs, hr, ← zpow_natCast (ι a) m,
        ← zpow_natCast (ι a) n, ← zpow_mul', ← zpow_mul',
        ← zpow_add₀ ((map_ne_zero _).mpr ha), e, zpow_one]
    · rw [mul_pow, swap, swap r, map_mul, map_zpow₀, map_zpow₀, he', he]

include ha in
public theorem power_descent (m : ℕ)
    (h : ∀ σ : AbsGal F, ∃ r, r ^ (2 * m) = ι a ∧ σ r = r) :
    ∃ y, y ^ m = a := by
  obtain ⟨r, hr, he⟩ := local_ind ha (2 * m) h
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_bot_iff_fixed _).mpr he
  change ι y = r ^ 2 at hy
  exact ⟨y, (ι).injective (by rw [map_pow, hy, ← pow_mul, hr])⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
