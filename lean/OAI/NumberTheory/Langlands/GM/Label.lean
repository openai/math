module

public import OAI.NumberTheory.Langlands.GM.Shape.Word

/-!
# Weights of word basis from any labeling of the standard basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ

namespace Shape


variable {L L' : Type} [AddCommGroup L] [AddCommGroup L']

def labels {J : Type} [Fintype J] [DecidableEq J] : Shape ι J → (ι → L) → J → L
  | .trivial, _ => 0
  | .taut, d => d
  | @Shape.dual _ _ _ _ _ _ s, d => -labels s d
  | @Shape.tens _ _ _ _ _ _ _ _ _ s t, d => fun j => labels s d j.1 + labels t d j.2
  | @Shape.plus _ _ _ _ _ _ _ _ _ s t, d => Sum.elim (labels s d) (labels t d)

lemma labels_map (s : Shape ι J) (d : ι → L) (f : L →+ L') :
    s.labels (fun i => f (d i)) = fun j => f (s.labels d j) := by
  induction s with
  | trivial => simp [labels]; rfl
  | taut => rfl
  | dual s ih =>
    rw [labels, labels, ih]
    ext; simp
  | tens s t ih jh =>
    simp only [labels, ih, jh, map_add]
  | plus s t ih jh =>
    rw [labels, labels, ih, jh]
    funext j; cases j <;> rfl

lemma da_diagonal (s : Shape ι J) (d : ι → ℂ) :
    s.da (diagonal d) = diagonal (s.labels d) := by
  induction s with
  | trivial => simp [da, labels]
  | taut => rfl
  | dual s ih => simp [da, labels, ih]
  | tens s t ih jh =>
    rw [da, labels, ih, jh]
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i = k <;> by_cases h' : j = l <;>
      simp [one_apply, h, h']
  | plus s t ih jh =>
    rw [da, labels, ih, jh]
    ext i j
    cases i <;> cases j <;> simp [diagonal_apply]
