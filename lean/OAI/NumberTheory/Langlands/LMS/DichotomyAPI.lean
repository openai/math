module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.LMS.Hom

/-!
# Purity dichotomy

Paper 1, Paper 7 wave-gaussian G7. A non-pure system splits as a
nontrivial midpoint of two systems on the same rows in a strong sense.
The homomorphisms are continuous and all ranks and displacement laws are
the averages of those obtained by mapping to the two systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

universe u
variable {C : Ac} [Tensor C] [Rows C]

structure HalfSplit (S : LMS C) where
  left : LMS C
  right : LMS C
  f : S.Hom left
  g : S.Hom right
  rk_eq {A} (x : S A) : rk x = (rk (f x) + rk (g x)) / 2
  displacement_eq {A} (x y : S A) :
    displacement x y =
      ((2 : ENNReal)⁻¹) • (displacement (f x) (f y) + displacement (g x) (g y))
  dist_sq {A} (x y : S A) :
    dist x y ^ 2 = (dist (f x) (f y) ^ 2 + dist (g x) (g y) ^ 2) / 2
  continuous_f (A) : Continuous (fun x : S A => f x)
  continuous_g (A) : Continuous (fun x : S A => g x)
  nontrivial : ∃ A, ∃ x : S A, rk (f x) ≠ rk (g x)

class DichotomyAPI : Prop where
  dichotomy {C : Ac.{u}} [Tensor C] [Rows C] (S : LMS C) :
    S.Pure ∨ Nonempty (HalfSplit S)

end OAI.NumberTheory.Langlands.LMS
