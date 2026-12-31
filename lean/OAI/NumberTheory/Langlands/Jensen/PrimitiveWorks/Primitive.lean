module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.Jensen.Tests
public import OAI.NumberTheory.Langlands.Jensen.Curve
public import OAI.NumberTheory.Langlands.Jensen.TameDefs
public import OAI.NumberTheory.Langlands.LMS.Convolution

/-!
# Primitive criterion for scalar systems

Paper 1 `calculus:jensen`, sample tests suffice to give joint Jensen;
combined with curve and sign operations this gives comparison for
general expressions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen

open BLine Rack

universe u v

/-- Scalar primitive criterion. Universe parameters for categories and
samples (field in the curve case) respectively. -/
class PrimitiveWorks : Prop where
  on {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C}
      {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
      [IsAlgClosed K] [CompleteSpace K] {U : Set (BLine K)}
      {g : Gens S K} {i : Side}
      (hc : S.Convolution) (hU : IsOpen U)
      (ht : ∀ {A} {x}, x ∈ g A → TameOn U x)
      (hr : ∀ {A} {x}, x ∈ g A → HarmOn U (fun z => rk (x z)))
      (h : SampleTestOn S U g i) : On S U g
  joint {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C}
      {Ω : Type v} {J : JensenTest Ω} {t : Finset Ω}
      {g : Gens S Ω} {i : Side}
      (hc : S.Convolution) (hf : FiniteTest J t)
      (hb : ∀ {A} {x}, x ∈ g A → HasBound x)
      (hr : ∀ {A} {x}, x ∈ g A → J.source (fun z => rk (x z)) = rk (x J.center))
      (h : OrderTest J t S g i) : Joint J S g

end OAI.NumberTheory.Langlands.Jensen
