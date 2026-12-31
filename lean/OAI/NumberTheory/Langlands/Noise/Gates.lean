module

public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.EN.Shift

/-!
# Gates on stacks of identical registers

Generic finite alphabets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open EN Lab

variable {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

section

variable [Nonempty α]

/-- A stack. -/
abbrev stack (ι α : Type) [Finite ι] [Finite α] [Nonempty α] : Lab finiteKit :=
  .ofFinite (ι → α)

/-- Singleton stack equivalence. -/
def singleGate : Gate (stack Unit α) (.ofFinite α) :=
  ⟨.funUnique Unit α, trivial⟩

/-- Reindex a stack. -/
def reindexGate (e : ι ≃ κ) : Gate (stack ι α) (stack κ α) :=
  ⟨e.arrowCongr (.refl α), trivial⟩

/-- Split a stack over a sum. -/
def sumGate : Gate (stack (ι ⊕ κ) α) ((stack ι α).prod (stack κ α)) :=
  ⟨Equiv.sumArrowEquivProdArrow ι κ α, trivial⟩

@[simp] theorem singleGate_apply (x : Unit → α) : singleGate x = x () := rfl

@[simp] theorem singleGate_symm_apply (x : α) : singleGate.symm x = fun _ ↦ x := rfl

@[simp]
theorem reindexGate_apply (e : ι ≃ κ) (x : ι → α) :
    reindexGate e x = x ∘ e.symm := rfl

@[simp]
theorem reindexGate_symm_apply (e : ι ≃ κ) (x : κ → α) :
    (reindexGate e).symm x = x ∘ e := rfl

theorem sumGate_apply (x : ι ⊕ κ → α) :
    sumGate x = (x ∘ Sum.inl, x ∘ Sum.inr) := rfl

theorem sumGate_symm_apply (x : ι → α) (y : κ → α) :
    sumGate.symm (x, y) = Sum.elim x y := rfl

end

variable [AddCommGroup α]

/-- Lower block shear. -/
def lowerGate (g : (ι → α) → κ → α) : Gate (stack (ι ⊕ κ) α) (stack (ι ⊕ κ) α) :=
  (sumGate.trans (shear (.ofFinite (κ → α)) ⟨g, trivial⟩)).trans sumGate.symm

/-- Upper block shear. -/
def upperGate (g : (κ → α) → ι → α) : Gate (stack (ι ⊕ κ) α) (stack (ι ⊕ κ) α) :=
  let e := reindexGate (α := α) (Equiv.sumComm ι κ)
  (e.trans (lowerGate g)).trans e.symm

theorem lowerGate_apply (g : (ι → α) → κ → α) (x : ι ⊕ κ → α) :
    lowerGate g x =
      Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr + g (x ∘ Sum.inl)) := rfl

theorem upperGate_apply (g : (κ → α) → ι → α) (x : ι ⊕ κ → α) :
    upperGate g x =
      Sum.elim (x ∘ Sum.inl + g (x ∘ Sum.inr)) (x ∘ Sum.inr) := by
  funext i
  cases i <;> rfl

theorem lowerGate_symm (g : (ι → α) → κ → α) :
    (lowerGate g).symm = lowerGate (-g) := Lab.Gate.ext fun _ ↦ rfl

theorem upperGate_symm (g : (κ → α) → ι → α) :
    (upperGate g).symm = upperGate (-g) := Lab.Gate.ext fun _ ↦ rfl

end OAI.NumberTheory.Langlands.Noise
