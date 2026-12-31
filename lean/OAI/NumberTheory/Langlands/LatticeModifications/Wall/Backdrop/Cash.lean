module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.BackdropBasic

/-! # Voltage current budget -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R}
variable {K : CFF.FunctionField R.k} {T U : Finset K.Places}
variable (b : Backdrop S K T) (w : S.Panel → ℝ)

def angles (k : K.Places) : ℝ :=
  ∑ i, w i * b.order i k

def cash : ℝ :=
  ∑ k ∈ T, b.angles w k

lemma cash_eq : b.cash w = ∑ i, w i * ∑ k ∈ T, (b.order i k : ℝ) := by
  unfold cash angles
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

lemma sum_angles (h : T ⊆ U) : ∑ k ∈ U, b.angles w k = b.cash w := by
  symm
  exact Finset.sum_subset h fun k _ hk => by simp [angles,b.order_off hk]

variable {b} {F : FieldOver R.toGround} {C : Scene S F}

lemma Ready.current [ReadingAPI]
    {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    {Γ : CFF.Frame F.K U A} {h : T ⊆ U} {δ}
    (hr : b.Ready Γ h δ)
    {x : C.Path A} (hx : x.Follows b Γ h δ) (z) :
    x.current w z = Γ.slope (b.angles w) (Berk.pt z) := by
  simp_rw [Scene.Path.current, hr.voltage hx, CFF.Frame.slope, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [angles,Finset.sum_mul,mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop
