module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Move
public import OAI.NumberTheory.Langlands.AG.Tangent.Dzero

/-! # Measured identities on counters -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG Space _root_.CategoryTheory Farm Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type}

open Tangent

variable (Q : Counter S σ)

abbrev Symbol := SymmetricAlgebra ℝ (Q.ι → ℝ)

abbrev mark := SymmetricAlgebra.ι ℝ (Q.ι → ℝ)

def pigment {A : Type*} [AddCommGroup A] [Module ℝ A] (h : (Q.ι → ℝ) →ₗ[ℝ] A) :
    Q.Symbol →ₐ[ℝ] SymmetricAlgebra ℝ (LinearMap.range h) :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℝ _).comp h.rangeRestrict)

abbrev Measured : Span Q.M.special.gd := LinearMap.range Q.H

def color : Q.Symbol →ₐ[ℝ] Chars Q.Measured := Q.pigment Q.H

@[simp] lemma color_mark (x) :
    Q.color (Q.mark x) = SymmetricAlgebra.ι ℝ Q.Measured (Q.H.rangeRestrict x) :=
  SymmetricAlgebra.lift_ι_apply _ _

variable [Finite σ]

def sign : Q.Symbol →ₐ[ℝ] Q.desk.Poly :=
  SymmetricAlgebra.lift ((Euler.dir.restrictScalars ℝ).comp rc)

@[simp] lemma sign_mark (x) :
    Q.sign (Q.mark x) = Q.desk.deriv x :=
  SymmetricAlgebra.lift_ι_apply _ _

namespace Battalion

universe u

def SoundDzero (B : Battalion.{u} S σ) [B.Rich] : Prop :=
  ∀ i (x : (B.q i).Symbol), Dzero _ ((B.q i).color x) →
    ∃ j, ∃ f : B.Move i j,
      (B.q j).desk.ZeroOn [(B.q j).desk.top] (f.poly ((B.q i).sign x))

/-- Eventual symbolic validity of Dzero derivations, with rich refinements. -/
def SoundDzeroAPI : Prop :=
  ∀ {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    (B : Battalion.{u} S σ) [B.Rich], B.SoundDzero

end Battalion
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
