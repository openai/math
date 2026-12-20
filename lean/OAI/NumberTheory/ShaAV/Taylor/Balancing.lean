module

public import Mathlib.Algebra.Algebra.Operations

public section
namespace SAV.Packet

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Inclusion after multiplying the left module by some unit. -/
@[expose]
def Below (M N : Submodule R A) : Prop :=
  ∃ u : A, IsUnit u ∧ ∀ x ∈ M, u * x ∈ N

local infix:50 " ≼ " => Below

namespace Below

variable {M M' N N' P : Submodule R A}

theorem of_le (h : M ≤ N) : M ≼ N := by
  refine ⟨1, isUnit_one, fun x hx ↦ ?_⟩
  rw [one_mul]
  exact h hx

theorem refl (M : Submodule R A) : M ≼ M :=
  of_le le_rfl

theorem trans (h₁ : M ≼ N) (h₂ : N ≼ P) : M ≼ P := by
  obtain ⟨u, hu, h₁⟩ := h₁
  obtain ⟨v, hv, h₂⟩ := h₂
  refine ⟨v * u, hv.mul hu, fun x hx ↦ ?_⟩
  rw [mul_assoc]
  exact h₂ _ (h₁ x hx)

theorem mul (hm : M ≼ M') (hn : N ≼ N') : M * N ≼ M' * N' := by
  obtain ⟨u, hu, hm⟩ := hm
  obtain ⟨v, hv, hn⟩ := hn
  have h : M * N ≤ (M' * N').comap (LinearMap.mulLeft R (u * v)) := by
    rw [Submodule.mul_le]
    intro x hx y hy
    change u * v * (x * y) ∈ M' * N'
    rw [mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (hm x hx) (hn y hy)
  exact ⟨u * v, hu.mul hv, fun _ hx ↦ h hx⟩

theorem pow (h : M ≼ N) (n : ℕ) : M ^ n ≼ N ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Below.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem eq_top (h : M ≼ N) (ht : M = ⊤) : N = ⊤ := by
  obtain ⟨_, ⟨u, rfl⟩, h⟩ := h
  subst M
  refine top_unique fun x _ ↦ ?_
  simpa using h (↑(u⁻¹) * x) trivial

theorem span_pair {ι κ : Type*} {f : ι → A} {g : κ → A} {u : A} (hu : IsUnit u)
    (h : ∀ i j, u * (f i * g j) ∈ M) :
    Submodule.span R (Set.range f) * Submodule.span R (Set.range g) ≼ M := by
  have h' : Submodule.span R (Set.range f) * Submodule.span R (Set.range g) ≤
      M.comap (LinearMap.mulLeft R u) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact h i j
  exact ⟨u, hu, fun _ hx ↦ h' hx⟩

end Below

variable {ι : Type*} (V : ι → Submodule R A)
variable (one : ∀ a, (1 : A) ∈ V a)
variable (pair : ∀ a c, ∃ b, V a * V b ≼ V c ^ 2)

include one pair

private theorem dyadic (k : ℕ) {i j : ℕ} (h : i + j + 1 = 2 ^ k) (a d c : ι) :
    V a ^ i * V d ^ j ≼ V c ^ (2 ^ k) := by
  induction k generalizing i j a d c with
  | zero =>
    simp only [pow_zero] at h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [pow_zero, pow_zero, one_mul, pow_zero, pow_one]
    exact Below.of_le (Submodule.one_le.mpr (one c))
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    have step {s t : ℕ} (hs : 2 ^ k ≤ s) (hst : s + t + 1 = 2 * 2 ^ k) (a d : ι) :
        V a ^ s * V d ^ t ≼ V c ^ (2 * 2 ^ k) := by
      obtain ⟨b, hb⟩ := pair a c
      obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs
      have e : s' + t + 1 = 2 ^ k := by omega
      rw [pow_add, mul_assoc]
      refine ((Below.refl _).mul (ih e a d b)).trans ?_
      rw [← mul_pow, pow_mul]
      exact hb.pow _
    by_cases hi : 2 ^ k ≤ i
    · exact step hi h a d
    · rw [mul_comm]
      exact step (by omega) (by omega) d a

/-- Transport spanning across centers with degree overhead two. -/
theorem transport (a c : ι) (n : ℕ) : V a ^ n ≼ V c ^ (n + 2) := by
  obtain ⟨k, klo, khi⟩ : ∃ k : ℕ, 2 ^ k ≤ n + 1 ∧ n + 1 < 2 ^ (k + 1) :=
    ⟨_, Nat.log2_self_le (by omega), Nat.lt_log2_self⟩
  rw [pow_succ] at khi
  let H := 2 ^ k
  let r := n + 2 - H
  have h₁ : H - 1 + 0 + 1 = H := by omega
  have h₂ : H - r + (r - 1) + 1 = H := by omega
  have b₁ := dyadic V one pair k (i := H - 1) (j := 0) h₁ a a c
  rw [pow_zero, mul_one] at b₁
  have b₂ := dyadic V one pair k h₂ c a c
  have en : H - 1 + (r - 1) = n := by omega
  have en' : n + 2 = r + H := by omega
  rw [en', ← en, pow_add, pow_add]
  refine (b₁.mul (Below.refl _)).trans ?_
  have eV : V c ^ H = V c ^ r * V c ^ (H - r) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ H)]
  conv_lhs => rw [eV, mul_assoc]
  exact (Below.refl _).mul b₂

end SAV.Packet
