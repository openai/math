module

public import OAI.NumberTheory.Langlands.WinDefs

/-!
# Window clocks

Translations as actions on window subobjects. These give a Bruhat–Tits lattice on the
gluing. They need not come from a literal group action by functors; in applications
they arise from (possibly non-coherent) functors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

variable {C : Ac} [Abel C] [Measured C]

/-- A clock shifts subobjects positively through persistence windows.

Shifts have to form an action and be compatible with clipping.
`advance` is monotonicity in time, expressed via the change map.
-/
structure Clock (X : Win C) where
  move : ∀ s {a b : ℝ}, Sb (X a b) → Sb (X (a + s) (b + s))
  mono : ∀ s {a b}, Monotone (move s (a := a) (b := b))
  len_move : ∀ s {a b} (U : Sb (X a b)), (len C).sb (move s U) = (len C).sb U
  move_push : ∀ s {a b c d}, a ≤ c → b ≤ d → ∀ U,
    move s ((X.ch a b c d).push U) =
      (X.ch (a + s) (b + s) (c + s) (d + s)).push (move s U)
  move_pull : ∀ s {a b c d}, a ≤ c → b ≤ d → ∀ U,
    move s ((X.ch a b c d).pull U) =
      (X.ch (a + s) (b + s) (c + s) (d + s)).pull (move s U)
  move_zero : ∀ {a b} (U : Sb (X a b)),
    move 0 U = (X.ch a b (a + 0) (b + 0)).push U
  move_add : ∀ s t {a b} (U : Sb (X a b)),
    move (s + t) U =
      (X.ch _ _ (a + (s + t)) (b + (s + t))).push (move t (move s U))
  advance : ∀ s, 0 ≤ s → ∀ {a b} (U : Sb (X a b)),
    (X.ch a b (a + s) (b + s)).push U ≤ move s U

end OAI.NumberTheory.Langlands.Win
