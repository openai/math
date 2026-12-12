module

public import OAI.NumberTheory.Transcendence.Exponential.RR.KStatement

/-!
# Keeping the same kernel
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves


variable {k : Type} [Field k] {L : Line k}

structure Seed (Y : Cover L) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  f : I → Y
  g : I → Y
  D : Polynomial k

attribute [instance] Seed.finite Seed.nonempty

def Packet.seed {Y : Cover L} [Algebra k qbar] {a b : k} {B : ℝ}
    (p : Packet Y a b B) : Seed Y := { p with }

structure Selector where
  run {k : Type} [Field k] [NumberField k] [Algebra k qbar]
    (L : Line k) (a : k) (Y : Cover L) : Seed Y

def Selector.Good (s : Selector) : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] [Algebra k qbar]
    (L : Line k) (a b : k), L.d.eval a ≠ 0 → L.d.eval b ≠ 0 → ∀ r : ℕ,
    ∃ C : ℕ,
      ∀ Y : Cover L, Cohesive (Y.tensor qbar) →
      Rich (Y.tensor qbar) r →
      (Nonempty (Y.Fiber (.id k) a) ∨ Nonempty (Y.Fiber (.id k) b)) →
      ∀ B : ℝ, (2 + Real.log Y.deg)^C ≤ B →
      FieldClaim Y a b B ∧ ∃ p : Packet Y a b B, p.seed = s.run L a Y

def Smart : Prop := ∃ s : Selector, s.Good

end OAI.NumberTheory.Transcendence.Exponential.RR.K
