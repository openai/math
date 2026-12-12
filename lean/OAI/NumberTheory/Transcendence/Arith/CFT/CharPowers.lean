module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Char
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Powers of a character
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open scoped Classical

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma ker_le_pow (χ : Char G) (i : ℕ) : χ.ker ≤ (χ ^ i).ker := by
  intro x hx
  rw [mem_ker, pow_apply, χ.mem_ker.mp hx, one_pow]

lemma exists_pow_of_ker_le {χ ψ : Char G} (hf : χ.ker.FiniteIndex) (h : χ.ker ≤ ψ.ker) :
    ∃ i < orderOf χ, χ ^ i = ψ := by
  let H := G ⧸ χ.ker
  let a : H →* qbar := QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl
  let b : H →* qbar := QuotientGroup.lift χ.ker ψ.toMonoidHom h
  have inj : Function.Injective a := by
    refine (injective_iff_map_eq_one a).mpr fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective χ.ker x
    exact fun h => (QuotientGroup.eq_one_iff g).mpr h
  have := χ.isCyclic_quotient hf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have ho := orderOf_eq_card_of_forall_mem_zpowers hg
  have hroot := IsPrimitiveRoot.orderOf (a g)
  rw [orderOf_injective a inj, ho] at hroot
  obtain ⟨i, hi, he⟩ := hroot.eq_pow_of_pow_eq_one (ξ := b g)
    (by rw [← map_pow, pow_card_eq_one', map_one])
  rw [χ.orderOf_eq hf]
  refine ⟨i, hi, ext fun x => ?_⟩
  rw [pow_apply]
  change a (x : H) ^ i = b (x : H)
  obtain ⟨m, heq⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  rw [← heq, map_zpow, map_zpow, ← he, ← zpow_natCast, ← zpow_natCast _ i, ← zpow_mul, ← zpow_mul, mul_comm]

lemma ker_pow_eq_of_coprime (χ : Char G) {i : ℕ} (hi : i.Coprime (orderOf χ)) :
    (χ ^ i).ker = χ.ker := by
  refine le_antisymm (fun x hx => ?_) (χ.ker_le_pow i)
  rw [mem_ker, pow_apply] at hx
  rw [mem_ker, ← orderOf_eq_one_iff, ← Nat.dvd_one, ← hi.gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) (orderOf_map_dvd (eval x) χ)

variable [CompactSpace G]

lemma ker_le_iff_pow (χ ψ : Char G) : χ.ker ≤ ψ.ker ↔ ∃ i : ℕ, χ ^ i = ψ :=
  ⟨fun h =>
      let ⟨i, _, hi⟩ := exists_pow_of_ker_le χ.finiteIndex_ker h
      ⟨i, hi⟩,
    by rintro ⟨i, rfl⟩; exact χ.ker_le_pow i⟩

lemma ker_pow_eq_iff (χ : Char G) (i : ℕ) :
    (χ ^ i).ker = χ.ker ↔ i.Coprime (orderOf χ) := by
  refine ⟨fun h => ?_, χ.ker_pow_eq_of_coprime⟩
  have he : orderOf (χ ^ i) = orderOf χ := by
    rw [orderOf_eq _ (χ ^ i).finiteIndex_ker, orderOf_eq _ χ.finiteIndex_ker, h]
  rw [IsOfFinOrder.orderOf_pow χ _ (orderOf_pos_iff.mp χ.orderOf_pos), Nat.div_eq_self] at he
  exact Nat.coprime_comm.mp (he.resolve_left χ.orderOf_pos.ne')

lemma ker_eq_iff_pow (χ ψ : Char G) :
    χ.ker = ψ.ker ↔ ∃ i : ℕ, i.Coprime (orderOf χ) ∧ χ ^ i = ψ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (ker_le_iff_pow ..).mp h.le
    exact ⟨i, (χ.ker_pow_eq_iff i).mp h.symm, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (χ.ker_pow_eq_of_coprime hi).symm

/-- Enumerate all powers. -/
def powers (χ : Char G) : Finset (Char G) :=
  (Finset.range (orderOf χ)).image (χ ^ ·)

lemma mem_powers {χ ψ : Char G} : ψ ∈ χ.powers ↔ χ.ker ≤ ψ.ker := by
  simp only [powers, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, _, he⟩ => (ker_le_iff_pow ..).mpr ⟨i, he⟩,
    exists_pow_of_ker_le χ.finiteIndex_ker⟩

omit [CompactSpace G] in
lemma card_powers (χ : Char G) : χ.powers.card = orderOf χ := by
  rw [powers, Finset.card_image_of_injOn, Finset.card_range]
  simpa using pow_injOn_Iio_orderOf (x := χ)

/-- Powers with the same kernel. -/
def faithfulPowers (χ : Char G) : Finset (Char G) :=
  χ.powers.filter (fun ψ => ψ.ker = χ.ker)

lemma mem_faithfulPowers {χ ψ : Char G} :
    ψ ∈ χ.faithfulPowers ↔ ψ.ker = χ.ker := by
  rw [faithfulPowers, Finset.mem_filter, mem_powers]
  exact and_iff_right_of_imp fun h => h.ge

/-- Powers with odd exponent. -/
def oddPowers (χ : Char G) : Finset (Char G) :=
  (χ ^ 2).powers.image (· * χ)

omit [CompactSpace G] in
lemma card_oddPowers (χ : Char G) : χ.oddPowers.card = orderOf (χ ^ 2) := by
  rw [oddPowers, Finset.card_image_of_injOn, card_powers]
  exact fun _ _ _ _ => mul_right_cancel

lemma mem_oddPowers_div {χ ψ : Char G} :
    ψ ∈ χ.oddPowers ↔ (χ ^ 2).ker ≤ (ψ / χ).ker := by
  simp only [oddPowers, Finset.mem_image, mem_powers, ← eq_div_iff_mul_eq']
  exact exists_eq_right

lemma mem_oddPowers {χ ψ : Char G} :
    ψ ∈ χ.oddPowers ↔ ∃ i : ℕ, Odd i ∧ χ ^ i = ψ := by
  rw [mem_oddPowers_div, ker_le_iff_pow]
  simp_rw [eq_div_iff_mul_eq', ← pow_mul, ← pow_succ]
  exact ⟨fun ⟨i, he⟩ => ⟨_, ⟨i, rfl⟩, he⟩, by rintro ⟨_, ⟨i, rfl⟩, he⟩; exact ⟨i, he⟩⟩

lemma oddPowers_subset {χ ψ : Char G} (h : ψ ∈ χ.oddPowers) :
    ψ.oddPowers ⊆ χ.oddPowers := by
  obtain ⟨i, hi, rfl⟩ := mem_oddPowers.mp h
  intro η hη
  obtain ⟨j, hj, rfl⟩ := mem_oddPowers.mp hη
  exact mem_oddPowers.mpr ⟨i * j, hi.mul hj, pow_mul ..⟩

lemma faithfulPowers_subset (χ : Char G) : χ.faithfulPowers ⊆ χ.oddPowers := by
  intro ψ hψ
  rw [mem_faithfulPowers] at hψ
  rw [mem_oddPowers_div]
  intro g hg
  rw [mem_ker, div_apply, div_eq_one_iff_eq (χ.ne_zero _)]
  rw [mem_ker, pow_apply] at hg
  have he : ψ g ^ 2 = 1 := by
    rw [← map_pow, ← mem_ker, hψ, mem_ker, map_pow, hg]
  have h : ψ g = 1 ↔ χ g = 1 := by rw [← mem_ker, ← mem_ker, hψ]
  by_cases hg' : χ g = 1
  · rw [h.mpr hg', hg']
  rw [(sq_eq_one_iff.mp hg).resolve_left hg', (sq_eq_one_iff.mp he).resolve_left (h.not.mpr hg')]

lemma mem_faithfulPowers_self (χ : Char G) : χ ∈ χ.faithfulPowers :=
  mem_faithfulPowers.mpr rfl

lemma mem_oddPowers_self (χ : Char G) : χ ∈ χ.oddPowers :=
  χ.faithfulPowers_subset χ.mem_faithfulPowers_self

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
