module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModel

/-!
# Curve package

Additional properties needed for the model of the base in the construction.
We use weight 2 and 3 functions `X(τ,t)`, `Y(τ,t)` (periods `τ,1`).
The model supplies function `s` of weight 1 and regular functions
corresponding to various functions normalized by powers of `s`.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane CongruenceSubgroup ModularForm

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

structure CurvePackage (M : ℕ) extends KSBase M where
  eval_p (z) : (u z).val.eval p = E₄ (times M z) / 12 / s z ^ 4
  eval_q (z) : (u z).val.eval q = -E₆ (times M z) / 216 / s z ^ 6
  smul_s (γ : Gamma1 M) (z) : s (γ.val • z) = denom γ.val z * s z
  diamond_s (γ : Gamma0 M) :
    ∃ r : Y.X.Raw, Y.X.RegOn Set.univ r ∧
      ∀ z, (u z).val.eval r = s (γ.val • z) / denom γ.val z / s z
  torsion :
    ∃ x y : Y.X.Raw, Y.X.RegOn Set.univ x ∧ Y.X.RegOn Set.univ y ∧ ∀ z : ℍ,
      (u z).val.eval x = weierX (times M z) z / s z ^ 2 ∧
      (u z).val.eval y = weierY (times M z) z / s z ^ 3

class CurvePackages : Prop where
  exists_package (M : ℕ) (hM : 5 ≤ M) : Nonempty (CurvePackage M)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
