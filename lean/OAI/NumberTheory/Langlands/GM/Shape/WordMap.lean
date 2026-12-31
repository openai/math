module

public import OAI.NumberTheory.Langlands.GM.Shape.Word
public import OAI.NumberTheory.Langlands.GM.Common

/-!
# Galois on words.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM.Shape

open _root_.Matrix
open scoped Kronecker
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ

variable (σ : ℂ ≃+* ℂ)

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
private theorem map_k (X : A) (Y : B) :
    (X ⊗ₖ Y).map σ = X.map σ ⊗ₖ Y.map σ := by
  ext ⟨_,_⟩ ⟨_,_⟩
  simp

theorem act_map (s : Shape ι J) (g : Aˣ) :
    s.act (glCongr σ g) = (s.act g).map σ := by
  induction s generalizing g
  case trivial => simp [act]
  case taut => rfl
  case dual _ ih => rw [act, act, ← map_inv, ih]; rfl
  case tens _ _ ih jh => rw [act, act, map_k, ih, jh]
  case plus _ _ ih jh => simp [act, ih, jh, fromBlocks_map]

theorem da_map (s : Shape ι J) (X : A) :
    s.da (X.map σ) = (s.da X).map σ := by
  induction s
  case trivial => simp [da]
  case taut => rfl
  case dual _ ih => rw [da, da, ih]; ext; simp
  case tens _ _ ih jh => simp [da, ih, jh, Matrix.map_add, map_k]
  case plus _ _ ih jh => simp [da, ih, jh, fromBlocks_map]
