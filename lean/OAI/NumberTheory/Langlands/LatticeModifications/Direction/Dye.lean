module

public import OAI.NumberTheory.Langlands.LatticeModifications.Direction

/-!
# The issuer's normal-symbol formula

Ingredient for the P5 visibility bound. The two supports are the clip and
its complement to a scalar. A single polynomial law in the width and
fee-relief directions. On clip support: the law with fee direction
flattened. On complementary support: the same minus the law itself.

This condition does not include effectiveness, scalar relation, eligibility
or affordability: those are separate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Direction

open Lab

variable {σ : Type} {L : Lab σ} (d : Direction L)

abbrev DyePowder (σ : Type) := MvPolynomial (Unit ⊕ σ) ℂ

/-- Columns: extra plus old-width directions. -/
def dyeMatrix (v : d.desk.ι → ℝ) : ((Unit ⊕ σ) → ℂ) →ₗ[ℂ] (d.desk.ι → ℂ) where
  toFun x := x (.inl ()) • rc v + d.old.lin (x ∘ Sum.inr)
  map_add' x y := by
    rw [Pi.add_apply, add_smul, show (x+y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr from rfl,
      map_add, add_add_add_comm]
  map_smul' a x := by
    rw [Pi.smul_apply, smul_assoc, show (a • x) ∘ Sum.inr = a • (x ∘ Sum.inr) from rfl,
      map_smul, ← smul_add, RingHom.id_apply]

def dye (v : d.desk.ι → ℝ) : DyePowder σ →ₐ[ℂ] d.desk.Poly :=
  Euler.pushDir (d.dyeMatrix v)


def Dye (s : d.desk.Script) (e f : d.desk.E) : Prop :=
  ∃ N : DyePowder σ, d.desk.Formula s [e] (d.dye 0 N) ∧
    d.desk.Formula s [f] (d.dye 0 N - d.dye (d.desk.v e) N)

variable (v : d.desk.ι → ℝ)
open MvPolynomial

theorem dye_left : d.dye v (X (.inl ())) = d.desk.deriv v := by
  classical
  rw [dye, Euler.pushDir_X]
  have h : Euler.axis (.inl ()) ∘ Sum.inr = (0 : σ → ℂ) := by
    ext
    simp [Euler.axis_eq_single]
  simp [dyeMatrix,h,Desk.deriv]
  simp [Euler.axis_eq_single]

theorem dye_right (i : σ) :
    d.dye v (X (.inr i)) = Euler.dir (d.old.lin (Euler.axis i)) := by
  classical
  rw [dye, Euler.pushDir_X]
  have h : Euler.axis (.inr i) ∘ (Sum.inr (α := Unit)) = (Euler.axis i : σ → ℂ) := by
    ext
    simp [Euler.axis_eq_single,Pi.single_apply]
  simp [dyeMatrix,h]
  simp [Euler.axis_eq_single]

end OAI.NumberTheory.Langlands.LatticeModifications.Direction

