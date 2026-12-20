module

public import OAI.NumberTheory.RankCircuits.Sharp.Zoom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Encoder

open NumberField

variable {K : Type} [Field K] {x y : K}

namespace Half

lemma integral (x : 𝓞 K) : Half (x : K) :=
  ⟨0, x, by simp⟩

lemma zero : Half (0 : K) :=
  integral (0 : 𝓞 K)

lemma one : Half (1 : K) :=
  integral (1 : 𝓞 K)

lemma add (hx : Half x) (hy : Half y) : Half (x+y) := by
  obtain ⟨m,u,hu⟩ := hx
  obtain ⟨n,v,hv⟩ := hy
  refine ⟨m+n, 2^n*u + 2^m*v, ?_⟩
  push_cast
  change _ = (2:K)^n*(u:K)+2^m*(v:K)
  rw [← hu, ← hv, pow_add]; ring

lemma neg (hx : Half x) : Half (-x) := by
  obtain ⟨m,u,hu⟩ := hx
  exact ⟨m,-u, by rw [mul_neg,hu]; rfl⟩

lemma mul (hx : Half x) (hy : Half y) : Half (x*y) := by
  obtain ⟨m,u,hu⟩ := hx
  obtain ⟨n,v,hv⟩ := hy
  exact ⟨m+n,u*v, by rw [pow_add,mul_mul_mul_comm, hu,hv]; rfl⟩

/-- Dyadic subring. -/
def ring (K : Type) [Field K] : Subring K where
  carrier := {x | Half x}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg
  one_mem' := one
  mul_mem' := mul

lemma mem_ring : x ∈ ring K ↔ Half x := Iff.rfl

lemma sub (hx : Half x) (hy : Half y) : Half (x-y) :=
  (ring K).sub_mem hx hy

lemma sum {I : Type*} {f : I → K} {s : Finset I} (h : ∀ i ∈ s, Half (f i)) :
    Half (∑ i ∈ s, f i) :=
  (ring K).sum_mem h

lemma pow (hx : Half x) (n : ℕ) : Half (x^n) :=
  (ring K).pow_mem hx n

lemma intCast (n : ℤ) : Half (n : K) :=
  intCast_mem (ring K) n

lemma natCast (n : ℕ) : Half (n : K) :=
  natCast_mem (ring K) n

lemma inv_two : Half (2⁻¹ : K) := by
  by_cases h : (2 : K) = 0
  · rw [h, inv_zero]
    exact zero
  exact ⟨1, 1, by rw [pow_one,mul_inv_cancel₀ h]; rfl⟩

lemma div_two (hx : Half x) : Half (x / 2) := by
  rw [div_eq_mul_inv]; exact hx.mul inv_two

lemma zpow_two (n : ℤ) : Half ((2:K)^n) := by
  have h : Half (2 : K) := natCast 2
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact inv_two.pow _


lemma eventually (h : Half x) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ y : 𝓞 K, (2:K)^n * x = y := by
  obtain ⟨m,u,e⟩ := h
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨2^k*u, ?_⟩
  rw [add_comm m k, pow_add, mul_assoc,e]
  push_cast
  rfl

end Half

end Encoder

end OAI.NumberTheory.RankCircuits.Sharp
