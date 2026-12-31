module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Blocked
import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Comparison
import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Bridge
import OAI.NumberTheory.Langlands.Tensor.CalculusChange
import OAI.NumberTheory.Langlands.Tensor.Modular.Normal
import OAI.NumberTheory.Langlands.Tensor.ModularAPI.ModularAPI
import OAI.NumberTheory.Langlands.Tensor.ModularClosure

/-!
# Blocked and unblocked comparisons agree

Also a precise dictionary for `Respects` as used in
`Price.ModularMinimal`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

variable [NumberField K] {X Y : Type} [Finite Y] [Nonempty Y]

theorem blocked_iff_modular {α β : Type} [Finite α] [Finite β]
    {A : Format Y α} {B : Format Y β} {t : α → K} {u : β → K}
    (ha : A.IsFull) (hb : B.IsFull)
    (ht : ∀ a, IsIntegral ℤ (t a)) (hu : ∀ a, IsIntegral ℤ (u a)) :
    Blocked A t B u ↔ Modular (Test.mk A t) (Test.mk B u) :=
  ⟨fun h => h.relation.modular ha hb, fun h => (strong ht hu h).blocked⟩

private theorem normalize (x : Test Y K) :
    ∃ (α : Y → Type) (_ : ∀ i, Finite (α i)) (t : (∀ i, α i) → K),
      (∀ a, IsIntegral ℤ (t a)) ∧ Equi x (Test.mk (Format.legs id) t) := by
  induction x using Test.ind_legs with
  | h u =>
    obtain ⟨c, ne, _, hint⟩ := clear u
    exact ⟨_, inferInstance, c • u, hint, Equi.scale _ _ ne⟩

attribute [local instance] modularAPI

/-- Respecting modular comparisons can be expressed as monotonicity
under blocked comparisons for integral arrays. Here we take finite
nonempty lists of distinct site labels, and one leg per site. -/
theorem respects_iff {p : Price X K} (hp : p.MatrixLaw .trivial) :
    p.Respects Modular ↔
      ∀ (S : Type) [Finite S] [Nonempty S] (f : S → X), Function.Injective f →
        ∀ (α β : S → Type) [∀ i, Finite (α i)] [∀ i, Finite (β i)]
          (t : (∀ i, α i) → K) (u : (∀ i, β i) → K),
          (∀ a, IsIntegral ℤ (t a)) → (∀ a, IsIntegral ℤ (u a)) →
          Blocked (Format.legs id) t (Format.legs id) u →
          (p.along f).eval (Format.legs id) t ≤ (p.along f).eval (Format.legs id) u := by
  constructor
  · intro h S _ _ f _ α β _ _ t u ht hu H
    exact h f ((blocked_iff_modular (Format.isFull_legs _) (Format.isFull_legs _) ht hu).mp H)
  · intro h S _ _ f x y hxy
    let i := Subtype.val (p := fun x => x ∈ Set.range f)
    let g := Set.rangeFactorization f
    have inj : Function.Injective i := Subtype.val_injective
    rw [show f = i ∘ g from rfl, ← p.along_along, Price.along_test, Price.along_test _ g y]
    obtain ⟨α, _, t, ht, eq⟩ := normalize (Test.relabel g x)
    obtain ⟨β, _, u, hu, eq'⟩ := normalize (Test.relabel g y)
    have hp' := hp.along i
    apply le_trans (hp'.of_restricts eq.bwd)
    apply le_trans _ (hp'.of_restricts eq'.fwd)
    apply h _ i inj _ _ _ _ ht hu
    apply (blocked_iff_modular (Format.isFull_legs _) (Format.isFull_legs _) ht hu).mpr
    exact (eq.modular eq').mp (ModularAPI.rules.relabel hxy g)

end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
