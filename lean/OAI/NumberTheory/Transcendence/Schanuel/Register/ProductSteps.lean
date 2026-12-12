module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Step
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Blocks
public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductMaps

/-!
Digit operations on products: pushes, pulls, steps and turns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable [StateSpace.Facts] [DigitScale.Facts] {ι : Type} {M : DigitScale ι}

namespace Register

variable {n : ι → ℕ}

/-! ## Arrow component criteria -/

theorem arrow_to_pair {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
    {γ : Type} [Finite γ] {g : Matrix (α₁ ⊕ α₂) γ (UltraGerm M.U ℂ)}
    {x₁ : Register M.toScaledFamily n α₁} {x₂ : Register M.toScaledFamily n α₂} {y : Register M.toScaledFamily n γ} :
    Arrow g y (pair x₁ x₂) ↔
      Arrow (g.submatrix Sum.inl id) y x₁ ∧ Arrow (g.submatrix Sum.inr id) y x₂ :=
  arrow_to_pair_aux (M.quasi_q n g)

theorem arrow_to_deck {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
    {γ : Type} [Finite γ] {g : Matrix (Sigma α) γ (UltraGerm M.U ℂ)}
    {x : ∀ j, Register M.toScaledFamily n (α j)} {y : Register M.toScaledFamily n γ} :
    Arrow g y (deck x) ↔
      ∀ j, Arrow (g.submatrix (Sigma.mk j) id) y (x j) :=
  arrow_to_deck_aux (M.quasi_q n g)

theorem arrow_to_lineup {J : Type} [Finite J]
    {γ : Type} [Finite γ] {g : Matrix J γ (UltraGerm M.U ℂ)}
    {x : J → Register M.toScaledFamily n Unit} {y : Register M.toScaledFamily n γ} :
    Arrow g y (lineup x) ↔
      ∀ j, Arrow (g.submatrix (fun _ : Unit => j) id) y (x j) :=
  arrow_to_lineup_aux (M.quasi_q n g)

theorem arrow_lineup_lineup {I J : Type} [Finite I] [Finite J]
    {g : Matrix I J (UltraGerm M.U ℂ)}
    {x : J → Register M.toScaledFamily n Unit} {y : I → Register M.toScaledFamily n Unit} :
    Arrow g (lineup x) (lineup y) ↔
      ∀ i j, Arrow (g i j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j) (y i) := by
  rw [arrow_to_lineup]
  apply forall_congr'
  intro i
  rw [arrow_from_lineup]
  apply forall_congr'
  intro j
  apply iff_of_eq
  congr 1
  ext
  simp

/-! ## Block maps -/

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')

theorem push_reindex (g : Matrix β α (UltraGerm M.U ℂ))
    (x : Register M.toScaledFamily n α) :
    push (Matrix.reindex d e g) (reindex e x) =
      reindex d (push g x) :=
  back_on_reindex d e (M.quasi_q n g)
    (q_reindex e d n g) 0 x

theorem pull_reindex (g : Matrix β α (UltraGerm M.U ℂ))
    (y : Register M.toScaledFamily n β) :
    pull (Matrix.reindex d e g) (reindex d y) =
      reindex e (pull g y) :=
  forward_on_reindex d e (M.quasi_q n g)
    (q_reindex e d n g) 1 y

theorem push_reindex_scalar
    [DecidableEq α] [DecidableEq α']
    (z : UltraGerm M.U ℂ) (x : Register M.toScaledFamily n α) :
    push (z • (1 : Matrix α' α' (UltraGerm M.U ℂ))) (reindex e x) =
      reindex e (push (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x) := by
  rw [scalar_reindex e, push_reindex]

theorem pull_reindex_scalar
    [DecidableEq α] [DecidableEq α']
    (z : UltraGerm M.U ℂ) (x : Register M.toScaledFamily n α) :
    pull (z • (1 : Matrix α' α' (UltraGerm M.U ℂ))) (reindex e x) =
      reindex e (pull (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x) := by
  rw [scalar_reindex e, pull_reindex]

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]

theorem push_pair (g₁ : Matrix β₁ α₁ (UltraGerm M.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm M.U ℂ))
    (x₁ : Register M.toScaledFamily n α₁) (x₂ : Register M.toScaledFamily n α₂) :
    push (Matrix.fromBlocks g₁ 0 0 g₂) (pair x₁ x₂) =
      pair (push g₁ x₁) (push g₂ x₂) :=
  back_on_pair (M.quasi_q n g₁) (M.quasi_q n g₂)
    (q_pair n g₁ g₂) 0 x₁ x₂

theorem pull_pair (g₁ : Matrix β₁ α₁ (UltraGerm M.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm M.U ℂ))
    (y₁ : Register M.toScaledFamily n β₁) (y₂ : Register M.toScaledFamily n β₂) :
    pull (Matrix.fromBlocks g₁ 0 0 g₂) (pair y₁ y₂) =
      pair (pull g₁ y₁) (pull g₂ y₂) :=
  forward_on_pair (M.quasi_q n g₁) (M.quasi_q n g₂)
    (q_pair n g₁ g₂) 1 y₁ y₂

theorem push_pair_scalar
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq (α₁ ⊕ α₂)]
    (z : UltraGerm M.U ℂ) (x₁ : Register M.toScaledFamily n α₁) (x₂ : Register M.toScaledFamily n α₂) :
    push (z • (1 : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (UltraGerm M.U ℂ))) (pair x₁ x₂) =
      pair (push (z • (1 : Matrix α₁ α₁ (UltraGerm M.U ℂ))) x₁) (push (z • (1 : Matrix α₂ α₂ (UltraGerm M.U ℂ))) x₂) := by
  rw [scalar_pair, push_pair]

theorem pull_pair_scalar
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq (α₁ ⊕ α₂)]
    (z : UltraGerm M.U ℂ) (x₁ : Register M.toScaledFamily n α₁) (x₂ : Register M.toScaledFamily n α₂) :
    pull (z • (1 : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (UltraGerm M.U ℂ))) (pair x₁ x₂) =
      pair (pull (z • (1 : Matrix α₁ α₁ (UltraGerm M.U ℂ))) x₁) (pull (z • (1 : Matrix α₂ α₂ (UltraGerm M.U ℂ))) x₂) := by
  rw [scalar_pair, pull_pair]

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]

theorem push_deck [DecidableEq J] (g : ∀ j, Matrix (β j) (α j) (UltraGerm M.U ℂ))
    (x : ∀ j, Register M.toScaledFamily n (α j)) :
    push (Matrix.blockDiagonal' g) (deck x) =
      deck (fun j => push (g j) (x j)) :=
  back_on_deck (fun j => M.quasi_q n (g j))
    (q_deck n g) 0 x

theorem pull_deck [DecidableEq J] (g : ∀ j, Matrix (β j) (α j) (UltraGerm M.U ℂ))
    (y : ∀ j, Register M.toScaledFamily n (β j)) :
    pull (Matrix.blockDiagonal' g) (deck y) =
      deck (fun j => pull (g j) (y j)) :=
  forward_on_deck (fun j => M.quasi_q n (g j))
    (q_deck n g) 1 y

theorem push_deck_scalar
    [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : UltraGerm M.U ℂ) (x : ∀ j, Register M.toScaledFamily n (α j)) :
    push (z • (1 : Matrix (Sigma α) (Sigma α) (UltraGerm M.U ℂ))) (deck x) =
      deck (fun j => push (z • (1 : Matrix (α j) (α j) (UltraGerm M.U ℂ))) (x j)) := by
  classical
  rw [scalar_deck, push_deck]

theorem pull_deck_scalar
    [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : UltraGerm M.U ℂ) (x : ∀ j, Register M.toScaledFamily n (α j)) :
    pull (z • (1 : Matrix (Sigma α) (Sigma α) (UltraGerm M.U ℂ))) (deck x) =
      deck (fun j => pull (z • (1 : Matrix (α j) (α j) (UltraGerm M.U ℂ))) (x j)) := by
  classical
  rw [scalar_deck, pull_deck]

end

section

variable {J : Type} [Finite J]

theorem push_lineup [DecidableEq J] (g : J → UltraGerm M.U ℂ)
    (x : J → Register M.toScaledFamily n Unit) :
    push (Matrix.diagonal g) (lineup x) =
      lineup (fun j => push (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) :=
  back_on_lineup (fun j => M.quasi_q n (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))
    (q_lineup n g) 0 x

theorem pull_lineup [DecidableEq J] (g : J → UltraGerm M.U ℂ)
    (y : J → Register M.toScaledFamily n Unit) :
    pull (Matrix.diagonal g) (lineup y) =
      lineup (fun j => pull (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (y j)) :=
  forward_on_lineup (fun j => M.quasi_q n (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))
    (q_lineup n g) 1 y

theorem push_lineup_scalar
    [DecidableEq J]
    (z : UltraGerm M.U ℂ) (x : J → Register M.toScaledFamily n Unit) :
    push (z • (1 : Matrix J J (UltraGerm M.U ℂ))) (lineup x) =
      lineup (fun j => push (z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) := by
  rw [Matrix.smul_one_eq_diagonal, push_lineup]

theorem pull_lineup_scalar
    [DecidableEq J]
    (z : UltraGerm M.U ℂ) (x : J → Register M.toScaledFamily n Unit) :
    pull (z • (1 : Matrix J J (UltraGerm M.U ℂ))) (lineup x) =
      lineup (fun j => pull (z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) := by
  rw [Matrix.smul_one_eq_diagonal, pull_lineup]

end

section
variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

theorem push_reindex_arg (e : α ≃ β) (x : Register M.toScaledFamily n α)
    (g : Matrix γ β (UltraGerm M.U ℂ)) :
    push g (reindex e x) =
      push (g.submatrix id e) x := by
  have h := push_reindex e.symm (Equiv.refl γ) g (reindex e x)
  rw [reindex_symm_cancel, reindex_refl] at h
  exact h.symm

theorem push_reindex_target (e : α ≃ β) (x : Register M.toScaledFamily n γ)
    (g : Matrix α γ (UltraGerm M.U ℂ)) :
    reindex e (push g x) =
      push (g.submatrix e.symm id) x := by
  have h := push_reindex (Equiv.refl γ) e g x
  rw [reindex_refl] at h
  exact h.symm

end

section
variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

theorem pull_reindex_arg (e : α ≃ β) (x : Register M.toScaledFamily n α)
    (g : Matrix β γ (UltraGerm M.U ℂ)) :
    pull g (reindex e x) =
      pull (g.submatrix e id) x := by
  have h := pull_reindex (Equiv.refl γ) e.symm g (reindex e x)
  rw [reindex_symm_cancel, reindex_refl] at h
  exact h.symm

theorem pull_reindex_target (e : α ≃ β) (x : Register M.toScaledFamily n γ)
    (g : Matrix γ α (UltraGerm M.U ℂ)) :
    reindex e (pull g x) =
      pull (g.submatrix id e.symm) x := by
  have h := pull_reindex e (Equiv.refl γ) g x
  rw [reindex_refl] at h
  exact h.symm

end

/-! ## Step and strip -/

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')

theorem strip_reindex (s : α' → ι → ℕ) (b : ι → ℕ)
    (x : Register M.toScaledFamily n α) :
    strip s b (reindex e x) =
      reindex e (strip (s ∘ e) b x) := by
  apply forward_on_reindex e e
    (M.quasi_slice n (s ∘ e) b (α := α))
  refine .of_forall fun i p => ?_
  funext a
  simp [ComplexDigits.slice_apply]

theorem reindex_step (s : ι → ℕ) :
    reindex e (step M.toScaledFamily n α s) = step M.toScaledFamily n α' s := by
  symm
  rw [step, ← reindex_anchor e]
  apply forward_on_reindex e e
    (M.quasi_place s 0 n α)
  exact .of_forall fun i p => rfl

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]

theorem strip_pair (s : (α₁ ⊕ α₂) → ι → ℕ) (b : ι → ℕ)
    (x₁ : Register M.toScaledFamily n α₁) (x₂ : Register M.toScaledFamily n α₂) :
    strip s b (pair x₁ x₂) =
      pair (strip (s ∘ Sum.inl) b x₁) (strip (s ∘ Sum.inr) b x₂) := by
  apply forward_on_pair
    (M.quasi_slice n (s ∘ Sum.inl) b (α := α₁)) (M.quasi_slice n (s ∘ Sum.inr) b (α := α₂))
  refine .of_forall fun i p => ?_
  funext a; cases a <;> rfl

theorem pair_step (s : ι → ℕ) :
    pair (step M.toScaledFamily n α₁ s) (step M.toScaledFamily n α₂ s) = step M.toScaledFamily n (α₁ ⊕ α₂) s := by
  symm
  rw [step, ← pair_anchor (α₁ := α₁) (α₂ := α₂)]
  apply forward_on_pair
    (M.quasi_place s 0 n α₁) (M.quasi_place s 0 n α₂)
  exact .of_forall fun i p => by funext a; cases a <;> rfl

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]

theorem strip_deck (s : (Sigma α) → ι → ℕ) (b : ι → ℕ)
    (x : ∀ j, Register M.toScaledFamily n (α j)) :
    strip s b (deck x) =
      deck (fun j => strip (s ∘ (Sigma.mk j)) b (x j)) := by
  apply forward_on_deck
    (fun j => M.quasi_slice n (s ∘ (Sigma.mk j)) b (α := (α j)))
  exact .of_forall fun i p => rfl

theorem deck_step (s : ι → ℕ) :
    deck (fun j => step M.toScaledFamily n (α j) s) = step M.toScaledFamily n (Sigma α) s := by
  symm
  rw [step, ← deck_anchor (α := α)]
  apply forward_on_deck
    (fun j => M.quasi_place s 0 n (α j))
  exact .of_forall fun i p => rfl

end

section

variable {J : Type} [Finite J]

theorem strip_lineup (s : J → ι → ℕ) (b : ι → ℕ)
    (x : J → Register M.toScaledFamily n Unit) :
    strip s b (lineup x) =
      lineup (fun j => strip (fun _ => s j) b (x j)) := by
  apply forward_on_lineup
    (fun j => M.quasi_slice n (fun _ => s j) b (α := Unit))
  exact .of_forall fun i p => rfl

theorem lineup_step (s : ι → ℕ) :
    lineup (fun _ => step M.toScaledFamily n Unit s) = step M.toScaledFamily n J s := by
  symm
  rw [step, ← lineup_anchor]
  apply forward_on_lineup
    (fun _ => M.quasi_place s 0 n Unit)
  exact .of_forall fun i p => rfl

end

end Register

/-! ## Plates -/

namespace FullRegister

open Register

section
variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')

theorem reindex_marker :
    reindex e (marker M α) = marker M α' :=
  reindex_step e _

theorem turn_reindex (g : Matrix β α (UltraGerm M.U ℂ))
    (x : FullRegister M α) :
    turn (Matrix.reindex d e g) (reindex e x) =
      reindex d (turn g x) := by
  unfold turn
  rw [push_reindex, reindex_sup, reindex_step]

theorem turn_reindex_scalar
    [DecidableEq α] [DecidableEq α']
    (z : UltraGerm M.U ℂ) (x : FullRegister M α) :
    turn (z • (1 : Matrix α' α' (UltraGerm M.U ℂ))) (reindex e x) =
      reindex e (turn (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x) := by
  rw [scalar_reindex e, turn_reindex]

variable {x : FullRegister M α}

theorem boxed_reindex {r} :
    Boxed r (reindex e x) ↔ Boxed r x := by
  unfold Boxed
  rw [← reindex_step e (M.N+r), ← reindex_step e (M.N-r), reindex_le_reindex, reindex_le_reindex]

theorem tight_reindex : Tight (reindex e x) ↔ Tight x := by
  simp only [Tight, boxed_reindex]

theorem padded_reindex : Padded (reindex e x) ↔ Padded x := by
  simp only [Padded, boxed_reindex]

end

section
variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]

theorem pair_marker :
    pair (marker M α₁) (marker M α₂) = marker M (α₁ ⊕ α₂) :=
  pair_step _

theorem turn_pair (g₁ : Matrix β₁ α₁ (UltraGerm M.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm M.U ℂ))
    (x₁ : FullRegister M α₁) (x₂ : FullRegister M α₂) :
    turn (Matrix.fromBlocks g₁ 0 0 g₂) (pair x₁ x₂) =
      pair (turn g₁ x₁) (turn g₂ x₂) := by
  unfold turn
  rw [push_pair, pair_sup, pair_step]

theorem turn_pair_scalar
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq (α₁ ⊕ α₂)]
    (z : UltraGerm M.U ℂ) (x₁ : FullRegister M α₁) (x₂ : FullRegister M α₂) :
    turn (z • (1 : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (UltraGerm M.U ℂ))) (pair x₁ x₂) =
      pair (turn (z • (1 : Matrix α₁ α₁ (UltraGerm M.U ℂ))) x₁) (turn (z • (1 : Matrix α₂ α₂ (UltraGerm M.U ℂ))) x₂) := by
  rw [scalar_pair, turn_pair]

variable {x₁ : FullRegister M α₁} {x₂ : FullRegister M α₂}

theorem boxed_pair {r} :
    Boxed r (pair x₁ x₂) ↔ Boxed r x₁ ∧ Boxed r x₂ := by
  unfold Boxed
  rw [← pair_step (M.N+r), ← pair_step (M.N-r), pair_le_pair, pair_le_pair]
  exact and_and_and_comm

theorem tight_pair : Tight (pair x₁ x₂) ↔ Tight x₁ ∧ Tight x₂ := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨a,b⟩ := boxed_pair.mp h
    exact ⟨⟨r,hr,a⟩,⟨r,hr,b⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨r,hr,g⟩ := a.common b
    exact ⟨r,hr,boxed_pair.mpr g⟩

theorem padded_pair : Padded (pair x₁ x₂) ↔ Padded x₁ ∧ Padded x₂ := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨a,b⟩ := boxed_pair.mp h
    exact ⟨⟨r,hr,a⟩,⟨r,hr,b⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨r,hr,g⟩ := a.common b
    exact ⟨r,hr,boxed_pair.mpr g⟩

end

section
variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]

theorem deck_marker :
    deck (fun j => marker M (α j)) = marker M (Sigma α) :=
  deck_step _

theorem turn_deck [DecidableEq J] (g : ∀ j, Matrix (β j) (α j) (UltraGerm M.U ℂ))
    (x : ∀ j, FullRegister M (α j)) :
    turn (Matrix.blockDiagonal' g) (deck x) =
      deck (fun j => turn (g j) (x j)) := by
  unfold turn
  rw [push_deck, deck_sup, deck_step]

theorem turn_deck_scalar
    [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : UltraGerm M.U ℂ) (x : ∀ j, FullRegister M (α j)) :
    turn (z • (1 : Matrix (Sigma α) (Sigma α) (UltraGerm M.U ℂ))) (deck x) =
      deck (fun j => turn (z • (1 : Matrix (α j) (α j) (UltraGerm M.U ℂ))) (x j)) := by
  classical
  rw [scalar_deck, turn_deck]

variable {x : ∀ j, FullRegister M (α j)}

theorem boxed_deck {r} :
    Boxed r (deck x) ↔ ∀ j, Boxed r (x j) := by
  unfold Boxed
  rw [← deck_step (M.N+r), ← deck_step (M.N-r), deck_le_deck, deck_le_deck, forall_and]

theorem tight_deck : Tight (deck x) ↔ ∀ j, Tight (x j) := by
  constructor
  · rintro ⟨r,hr,h⟩ j
    exact ⟨r,hr,boxed_deck.mp h j⟩
  · intro h
    obtain ⟨r,hr,g⟩ := Tight.uniform h
    exact ⟨r,hr,boxed_deck.mpr g⟩

theorem padded_deck : Padded (deck x) ↔ ∀ j, Padded (x j) := by
  constructor
  · rintro ⟨r,hr,h⟩ j
    exact ⟨r,hr,boxed_deck.mp h j⟩
  · intro h
    obtain ⟨r,hr,g⟩ := Padded.uniform h
    exact ⟨r,hr,boxed_deck.mpr g⟩

end

section
variable {J : Type} [Finite J]

theorem lineup_marker :
    lineup (fun _ => marker M Unit) = marker M J :=
  lineup_step _

theorem turn_lineup [DecidableEq J] (g : J → UltraGerm M.U ℂ)
    (x : J → FullRegister M Unit) :
    turn (Matrix.diagonal g) (lineup x) =
      lineup (fun j => turn (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) := by
  unfold turn
  rw [push_lineup, lineup_sup, lineup_step]

theorem turn_lineup_scalar
    [DecidableEq J]
    (z : UltraGerm M.U ℂ) (x : J → FullRegister M Unit) :
    turn (z • (1 : Matrix J J (UltraGerm M.U ℂ))) (lineup x) =
      lineup (fun j => turn (z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) := by
  rw [Matrix.smul_one_eq_diagonal, turn_lineup]

variable {x : J → FullRegister M Unit}

theorem boxed_lineup {r} :
    Boxed r (lineup x) ↔ ∀ j, Boxed r (x j) := by
  unfold Boxed
  rw [← lineup_step (M.N+r), ← lineup_step (M.N-r), lineup_le_lineup, lineup_le_lineup, forall_and]

theorem tight_lineup : Tight (lineup x) ↔ ∀ j, Tight (x j) := by
  constructor
  · rintro ⟨r,hr,h⟩ j
    exact ⟨r,hr,boxed_lineup.mp h j⟩
  · intro h
    obtain ⟨r,hr,g⟩ := Tight.uniform h
    exact ⟨r,hr,boxed_lineup.mpr g⟩

theorem padded_lineup : Padded (lineup x) ↔ ∀ j, Padded (x j) := by
  constructor
  · rintro ⟨r,hr,h⟩ j
    exact ⟨r,hr,boxed_lineup.mp h j⟩
  · intro h
    obtain ⟨r,hr,g⟩ := Padded.uniform h
    exact ⟨r,hr,boxed_lineup.mpr g⟩

end

section
variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

theorem turn_reindex_arg (e : α ≃ β) (x : FullRegister M α)
    (g : Matrix γ β (UltraGerm M.U ℂ)) :
    turn g (reindex e x) =
      turn (g.submatrix id e) x := by
  have h := turn_reindex e.symm (Equiv.refl γ) g (reindex e x)
  rw [reindex_symm_cancel, reindex_refl] at h
  exact h.symm

theorem turn_reindex_target (e : α ≃ β) (x : FullRegister M γ)
    (g : Matrix α γ (UltraGerm M.U ℂ)) :
    reindex e (turn g x) =
      turn (g.submatrix e.symm id) x := by
  have h := turn_reindex (Equiv.refl γ) e g x
  rw [reindex_refl] at h
  exact h.symm

end

end FullRegister
end OAI.NumberTheory.Transcendence.Schanuel
