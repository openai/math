module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Patterns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductInput
public import OAI.Analysis.Langlands.PSquare.SquareSequence
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalSections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.DownSES
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Motion
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Boundary

/-!
# Pairing and descent conclusions

Statement-only façade for the main pairing and descent theorems of FC.
`U.ext.seq` is the short exact sequence.
Sections specified even before sheafification; injection certified in
sheafification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product

open Analysis.Langlands

attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions Lift Filter Topology

variable {k : Type} [Field k] [Points k]
    {G : Ground} [ContinuousConstSMul G.Z G.Pt]
    {D : Display k} {S : Deck D G.Z} {U : Setup D (Div G)}
    {H : Harmonic G.K}

section
variable [HaveOmega k] [IsSite D] [U.Good] (m : U.Motion S)

def bookAction : U.ext.seq.Action S where
  a := m.action.onA
  c := m.action.onC
  b := m.action.onB
  i := m.action.maps_i
  p := m.action.maps_π

variable (deg : Div G →ₗ[ℝ] ℝ) (f : H ≃ₗ[ℂ] Γₘ U.family.O)
    (ι : Pairs G H →ₗ[ℝ] Γₘ U.ext.B)

structure Manifest : Prop where
  profile : m.p = G.turn
  forms : Presheaf.IsSheaf D.J U.family.O
  forms_pull (z x) : (m.descends.down (Ω k)).pull z (f x) = f (H.pull z x)
  convergence (x y) :
    U.family.Converges (fun n => f (x n)) (f y) ↔ Tendsto x atTop (𝓝 y)
  inclusion : Function.Injective (Γₘ.map (toSheafify D.J U.ext.B) ∘ₗ ι)
  formula {t a} (ha : PSquare.Via t a) (p X) :
    ((ι (t,p)).app X).val = ((U.dec X).tsq (fun n =>
      Square.map (U.family.atO (f.toLinearMap.restrictScalars ℝ) X) (a n)), p)
  equivariant (z x) : (bookAction m).b.pull z (ι x) = ι (pull G H z x)
  lift : ∃ l : plane G H deg →ₗ[ℝ] Γₘ U.ext.C,
    (∀ x, Γₘ.map U.ext.seq.p (l x) = ι x.val) ∧
    (∀ z x, ∃ h, (bookAction m).c.pull z (l x) = l ⟨pull G H z x.val, h⟩)
  quotient (J : Subgroup G.Z) :
    let a := ((bookAction m).twist (weight G)).via J.subtype
    ∃ d : invariants G H J →ₗ[ℝ] Γₘ a.b.pre,
      (∀ x, (a.b.invariants (d x)).val = ι x.val) ∧
      let δ := a.seq.boundary ∘ₗ d
      (∀ x, δ x = 0 ↔ PSquare.trace x.val.1 = deg x.val.2) ∧
      ∃ y, δ y ≠ 0 ∧ ∀ x, δ x = (PSquare.trace x.val.1 - deg x.val.2) • δ y

end

variable (G S U)

/-- Main pairing conclusions with section identification f. -/
def Coupled (deg : Div G →ₗ[ℝ] ℝ) (f : H ≃ₗ[ℂ] Γₘ U.family.O) : Prop :=
  ∃ (_ : HaveOmega k) (_ : IsSite D) (_ : U.Good) (m : U.Motion S), ∃ ι,
    Manifest m deg f ι

end OAI.NumberTheory.Langlands.FundamentalCurve.Product
