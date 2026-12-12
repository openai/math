module

public import OAI.NumberTheory.Transcendence.Modularity.Residual

/-!
# Weighted counts of residual systems

Generic predicates on Entry multiplicities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

namespace Pat

variable {p : Primes} (ρ : Res p)

open Classical in
def mass (μ : Entry → ℕ) (m i : ℕ) (f : NF m) : ℕ :=
  if Entry.Residual ⟨m,i,f⟩ ρ then μ ⟨m,i,f⟩ else 0

/-- Pair counting relation between two problems: residual count in the
first, at weights (m,i), equals m+1 times the (0,0)-count in the other.
Useful also with equal problems.
-/
structure Paired (μ ν : Entry → ℕ) : Prop where
  left (m i) : Function.HasFiniteSupport (mass ρ μ m i)
  right (m i) : Function.HasFiniteSupport (mass ρ ν m i)
  eqn (m i) : ∑ᶠ f, mass ρ μ m i f = (m+1) * ∑ᶠ f, mass ρ ν 0 0 f

variable {ρ}

theorem mass_congr {μ ν : Entry → ℕ} (h : ∀ e : Entry, e.Residual ρ → μ e = ν e) :
    mass ρ μ = mass ρ ν := by
  funext m i f
  unfold mass
  split
  · exact h _ ‹_›
  · rfl

theorem mass_add (μ ν : Entry → ℕ) :
    mass ρ (μ + ν) = mass ρ μ + mass ρ ν := by
  funext m i f
  simp only [mass, Pi.add_apply]
  split <;> simp

theorem mass_zero : mass ρ 0 = 0 := by funext; simp [mass]

namespace Paired

private theorem fin_add {ι : Type} {a b : ι → ℕ} :
    Function.HasFiniteSupport (a+b) ↔ Function.HasFiniteSupport a ∧ Function.HasFiniteSupport b := by
  have : Function.support (a+b) = Function.support a ∪ Function.support b := by
    ext; simp; tauto
  unfold Function.HasFiniteSupport
  simp [this]

variable {μ ν μ' ν' : Entry → ℕ}

theorem congr (h : Paired ρ μ ν)
    (hl : ∀ e : Entry, e.Residual ρ → μ e = μ' e)
    (hr : ∀ e : Entry, e.Residual ρ → ν e = ν' e) :
    Paired ρ μ' ν' := by
  constructor <;> intro m i
  · rw [← mass_congr hl]; exact h.left ..
  · rw [← mass_congr hr]; exact h.right ..
  · rw [← mass_congr hl, ← mass_congr hr]; exact h.eqn ..

theorem zero : Paired ρ 0 0 := by
  constructor <;> intro m i <;> simp [mass_zero, Function.HasFiniteSupport]

theorem add (h : Paired ρ μ ν) (k : Paired ρ μ' ν') : Paired ρ (μ + μ') (ν + ν') := by
  constructor <;> intro m i <;> simp only [mass_add, Pi.add_apply]
  · exact fin_add.mpr ⟨h.left .., k.left ..⟩
  · exact fin_add.mpr ⟨h.right .., k.right ..⟩
  · rw [finsum_add_distrib (h.left ..) (k.left ..),
      finsum_add_distrib (h.right ..) (k.right ..), h.eqn, k.eqn, mul_add]

theorem mul (h : Paired ρ μ ν) (n : ℕ) :
    Paired ρ (fun e => n * μ e) (fun e => n * ν e) := by
  induction n with
  | zero => apply zero.congr <;> simp
  | succ n ih => apply (ih.add h).congr <;> simp [Nat.succ_mul]

theorem sub (h : Paired ρ μ ν) (k : Paired ρ μ' ν') {α β : Entry → ℕ}
    (hl : ∀ e : Entry, e.Residual ρ → μ e = α e + μ' e)
    (hr : ∀ e : Entry, e.Residual ρ → ν e = β e + ν' e) :
    Paired ρ α β := by
  obtain ⟨l,r,t⟩ := h.congr (μ' := α + μ') (ν' := β + ν') hl hr
  simp only [mass_add, Pi.add_apply, fin_add] at l r t
  refine ⟨fun m i => (l m i).1, fun m i => (r m i).1, fun m i => ?_⟩
  specialize t m i
  rw [finsum_add_distrib (l m i).1 (l m i).2,
    finsum_add_distrib (r 0 0).1 (r 0 0).2, mul_add, k.eqn] at t
  exact add_right_cancel t

theorem pos_iff {m i : ℕ} (h : Function.HasFiniteSupport (mass ρ μ m i)) :
    (0 < ∑ᶠ f, mass ρ μ m i f) ↔
      ∃ f : NF m, Entry.Residual ⟨m,i,f⟩ ρ ∧ 0 < μ ⟨m,i,f⟩ := by
  constructor
  · contrapose!
    intro hc
    have hz : mass ρ μ m i = 0 := by
      funext f
      simp only [mass, Pi.zero_apply]
      split
      · exact Nat.eq_zero_of_le_zero (hc _ ‹_›)
      · rfl
    simp [hz]
  · rintro ⟨f, hr, hp⟩
    exact finsum_pos (fun _ => Nat.zero_le _) ⟨f, by simpa [mass, hr]⟩ h

theorem exists_iff (h : Paired ρ μ ν) (m i : ℕ) :
    (∃ f : NF m, Entry.Residual ⟨m,i,f⟩ ρ ∧ 0 < μ ⟨m,i,f⟩) ↔
      ∃ f : NF 0, Entry.Residual ⟨0,0,f⟩ ρ ∧ 0 < ν ⟨0,0,f⟩ := by
  rw [← pos_iff (h.left m i), ← pos_iff (h.right 0 0), h.eqn]
  simp

end Paired
end Pat
end OAI.NumberTheory.Transcendence.Modularity
