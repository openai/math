module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Kernel splitting axioms (Paper 2, `fc:fm:patch`)

A grove indexes normalized measurements on nonzero grades. In an application a grade
has an operator action of the ring and can be split into the kernel of an operator and
its quotient. If one of these is zero, that child can be chosen arbitrarily.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

/-- Normalized rank measurements on grades with kernel splitting. -/
structure Grove (R G : Type) [CommRing R] where
  ker : G → R → G
  quot : G → R → G
  /-- Normalized size of the quotient (thus of the image). -/
  size : G → R → ℝ
  ann : G → Ideal R
  size_nonneg (g b) : 0 ≤ size g b
  size_le_one (g b) : size g b ≤ 1
  proper (g) : 1 ∉ ann g
  ker_ann {g b} : size g b < 1 → ann g ≤ ann (ker g b)
  ker_mem {g b} : size g b < 1 → b ∈ ann (ker g b)
  quot_mem {g b x} : 0 < size g b → b * x ∈ ann g → x ∈ ann (quot g b)
  size_split (g b x) : (1 - size g b) * size (ker g b) x +
    size g b * size (quot g b) x ≤ size g x

namespace Grove

variable {R G : Type} [CommRing R] (S : Grove R G)

lemma quot_ann {g b} (h : 0 < S.size g b) : S.ann g ≤ S.ann (S.quot g b) :=
  fun _ hx => S.quot_mem h (Ideal.mul_mem_left _ _ hx)

/-- Reachability by positive-weight edges. -/
inductive Reach : G → G → Prop
 | refl (g) : Reach g g
 | trans {g h i} : Reach g h → Reach h i → Reach g i
 | ker {g b} : S.size g b < 1 → Reach g (S.ker g b)
 | quot {g b} : 0 < S.size g b → Reach g (S.quot g b)

variable {S}

lemma Reach.ann {g h} (r : S.Reach g h) : S.ann g ≤ S.ann h := by
  induction r with
  | refl => exact le_rfl
  | trans _ _ ih jh => exact ih.trans jh
  | ker h => exact S.ker_ann h
  | quot h => exact S.quot_ann h

end Grove

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
