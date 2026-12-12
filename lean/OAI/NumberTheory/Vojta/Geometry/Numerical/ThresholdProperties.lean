module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.SlopeBounds

/-!
# ThresholdComparison facts for numerical equivalence and the threshold formula
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory AlgebraicGeometry Numerical

structure ThresholdPropertiesAt
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π] : Prop where
  zeros_finite (hdim : topologicalKrullDim X = 1)
      (L : X.Line) (s : X.Raw) (hs : L.Reg s) (hne : s ≠ 0) :
    let len := fun x => Module.length (X.Os x) ((X.Os x) ⧸ Ideal.span {s x})
    (∀ x, len x < ⊤) ∧ (Function.support len).Finite ∧
      (∀ x, len x ≠ 0 → IsClosed {x})
  degree_def (hdim : topologicalKrullDim X = 1) (L : X.Line) (d : ℤ) :
    IsDegree L d ↔ degree L = d
  degree_section (hdim : topologicalKrullDim X = 1)
      (L : X.Line) (s : X.Raw) (hs : L.Reg s) (hne : s ≠ 0) :
    degree L = zeros s
  degree_mul (hdim : topologicalKrullDim X = 1) (L M : X.Line) :
    degree (L * M) = degree L + degree M
  num_mul (L M : X.Line) : numClass (L * M) = numClass L + numClass M
  num_iso (L M : X.Line) : L.Isomorphic M → numClass L = numClass M
  curves (L : X.Line) (a b : Test X) :
    Set.range a.i = Set.range b.i → degrees L a = degrees L b
  eff_cartier :
    (numClass '' Set.ofPred Eff : Set (NOne X)) =
      {v | ∃ I : X.IdealSheafData, I.IsCartier ∧ numClass (cartierLine I) = v}
  finite_dim : FiniteDimensional ℝ (NOne X)
  topology [t : TopologicalSpace (NOne X)] [IsTopologicalAddGroup (NOne X)]
      [ContinuousSMul ℝ (NOne X)] [T2Space (NOne X)] :
    numericalTopology (NOne X) = t
  independent (D : Set X) (H : X.Line) (t : ℝ) (g : GoodTau π D H t)
      {Y : Scheme.{0}} [IsIntegral Y] [Nontrivial Y] (i : Y ⟶ X) [IsClosedImmersion i]
      (hne : i ⁻¹' badUnion π D ≠ Set.univ)
      {V V' : Scheme.{0}} (f : V ⟶ Y) (hf : Resolves (i ≫ π) (i ⁻¹' D) f)
      (f' : V' ⟶ Y) (hf' : Resolves (i ≫ π) (i ⁻¹' D) f') :
    pseudoeffectiveThreshold
        (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D)) ((f ≫ i).lineMap H)
    = pseudoeffectiveThreshold
        (logCanonical (f' ≫ i ≫ π) (f' ⁻¹' i ⁻¹' D)) ((f' ≫ i).lineMap H)

def ThresholdComparisonTheorem : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π], ThresholdPropertiesAt π

end OAI.NumberTheory.Vojta.Geometry
