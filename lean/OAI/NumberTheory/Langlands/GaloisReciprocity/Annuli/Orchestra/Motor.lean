module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect.Panel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Dress

/-!
# Tapes before restriction of scalars
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra

open scoped TensorProduct Matrix.Norms.Elementwise
open Paint Reflect Costume Pricing Disc ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt Tube Index Axle

variable {p : ℕ}[Fact p.Prime][Theory]
variable {L : Type}[NontriviallyNormedField L][NormedAlgebra ℚ_[p] L]
variable {I : Type}[Fintype I][DecidableEq I]

structure Motor (k : ℕ) (a : ℕ) (sharp : Bool) (c : I → Shade) (v : Gp p → Tape I L) where
  blade : Matrix I I (L⊗[ℚ_[p]] Poly p)
  back : Matrix I I (L⊗[ℚ_[p]] Poly p)
  front : blade * back = tL p L ^ k •1
  rear : back * blade = tL p L ^ k •1
  frob : Matrix I I L
  unit : IsUnit frob
  mon : Matrix I I L
  phi : blade.map (phiL p L) = blade * frob.map (algebraMap _ _)
  diff : blade.map (diffL p L) = -(blade * mon.map (algebraMap _ _))
  galois : ∀ᶠ g in 𝓝 1, ∃ A : Matrix I I L,
     A.map (algebraMap _ _) * blade.map (galoisL p L g) = blade ∧
     ‖A‖ ≤ 1 ∧ ∀ x, v g x = A.mulVec x
  weight : I → ℕ
  small : ∀ i, weight i ≤ k
  palette : I → ℝ
  phase : ∀ i, Phase sharp (c i) (palette i)

  ref : Change I (Scene p L a)
  fixed : ∀ᶠ j in germ p, ref.val.map (dye L (stir a j)) = ref.val
  basis : Change I (Scene p L a)
  split : blade.map (dye L (view p a)) * ref.val =
       basis.val* Matrix.diagonal (fun i => glassBead p L a ^ weight i)
  U : Change I (Scene p L a)
  V : Change I L
  Z : Change I (Scene p L a)
  factor : basis = U * cross (algebraMap _ _) V * Z
  upper : ∀ i j, ¬ c i ≤ c j → U.val i j = 0
  lower : ∀ i j, ¬ c i ≤ c j → U⁻¹.val i j = 0
  safe : Safe V
  block : Block palette V
  grade : Block weight Z

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra
