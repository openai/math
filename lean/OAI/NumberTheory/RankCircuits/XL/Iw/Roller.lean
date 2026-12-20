module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Wind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
  {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type}

variable (W : Kq p →* End ℤ_[p] H) (J : ι → End ℤ_[p] H)

/-- Generated from depth operators without constant term.
Only integer coefficients required. -/
inductive Rolls (D : ι → End ℤ_[p] H) : End ℤ_[p] H → Prop where
  | step (i) : Rolls D (D i)
  | add {f g} : Rolls D f → Rolls D g → Rolls D (f + g)
  | sub {f g} : Rolls D f → Rolls D g → Rolls D (f - g)
  | mul {f g} : Rolls D f → Rolls D g → Rolls D (f * g)

/-- Properties of an operator controlling depth growth. -/
structure Roller (D : ι → End ℤ_[p] H) (E : Submodule ℤ_[p] H) (b : End ℤ_[p] H) (C : ℕ)
    : Prop where
  rolls : Rolls D b
  finite : {x | x ∈ E ∧ b x = 0}.Finite
  slope : ∀ F : Submodule ℤ_[p] H, Holds D F → (∀ x ∈ F, p.val • x = 0 → x ∈ E) →
    ∀ m : ℕ, ∀ x ∈ F, p.val ^ m • x = 0 → b x = 0 → Cool D (C*m) x

variable {W J} {n d : ℕ} {x y : H} {M : Submodule ℤ_[p] H}
  {δ : End ℤ_[p] H}

variable {D : ι → End ℤ_[p] H} {b : End ℤ_[p] H}

namespace Rolls

lemma commutes (r : Rolls D b) (h : ∀ i, Commute δ (D i)) : Commute δ b := by
  induction r with
  | step i => exact h i
  | add _ _ i j => exact i.add_right j
  | sub _ _ i j => exact i.sub_right j
  | mul _ _ i j => exact i.mul_right j

lemma holds (r : Rolls D b) (h : Holds D M) (hx : x ∈ M) : b x ∈ M := by
  induction r generalizing x with
  | step i => exact h i hx
  | add _ _ i j => exact M.add_mem (i hx) (j hx)
  | sub _ _ i j => exact M.sub_mem (i hx) (j hx)
  | mul _ _ i j => exact i (j hx)

lemma down (r : Rolls D b) (hx : Cool D d x) : Cool D (d-1) (b x) := by
  induction r generalizing x with
  | step i => exact hx.down i
  | add _ _ i j => exact (i hx).add (j hx)
  | sub _ _ i j => exact (i hx).sub (j hx)
  | mul _ _ i j => exact i ((j hx).mono (Nat.sub_le ..))

lemma gusts (r : Rolls (kPieces W) b) : Rolls (gust W J) b := by
  induction r with
  | step i => exact Rolls.step (.inl i) (D := gust W J)
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | mul _ _ i j => exact i.mul j

end Rolls

end OAI.NumberTheory.RankCircuits.XL.Iw
