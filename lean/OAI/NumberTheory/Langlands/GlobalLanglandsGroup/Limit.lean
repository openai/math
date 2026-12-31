module

public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.DetNorm

/-!
# A weak form of limit multiplicity, by matching matrix coefficients on compacta

For use in supplying a witness at any finite prime of Q detecting monodromy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

open _root_.NumberField _root_.MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable (p : FinPlace ℚ) (w : InfinitePlace ℚ)

abbrev shell : Subgroup (MGL 2 w.Comp) := MGL.detNorm.ker

def LimitMult : Prop :=
  ∀ (p : FinPlace ℚ) (w : InfinitePlace ℚ)
    (μ : Measure (MGL 2 p.Comp)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure (shell w)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (f : MGL 2 p.Comp → ℂ) (g : shell w → ℂ),
    Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
    ∀ S : Set (MGL 2 p.Comp × shell w), IsCompact S →
    ∃ (I : Type) (π : I → UCusp ℚ 2) (x : ∀ i, (π i).rep),
      (∀ i, (π i).Centered) ∧ ∀ s t, (s,t) ∈ S →
      HasSum
        (fun i ↦ ⟪x i, (π i).rep.ρ (MGL.single p.toPlace s *
          MGL.single w.toPlace t.val) (x i)⟫_ℂ)
        ((∫ y, conj (f y) * f (y*s) ∂μ) *
         (∫ y, conj (g y) * g (y*t) ∂ν))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
