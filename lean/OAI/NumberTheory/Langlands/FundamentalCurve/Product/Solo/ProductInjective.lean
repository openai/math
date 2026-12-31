module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductBase
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Packets

/-! Injectivity into sections of B. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo

open Analysis.Langlands
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
  (s : Solo G S l deg)

include s

theorem nonvoid : ∃ X : D.Test, ¬ Locally X (fun _ _ => False) := by
  by_contra! hex
  obtain ⟨p,hp,-⟩ := s.unit
  have h : U.ext.Global (l.label (0,p)) 0 := fun X =>
    (hex X).mono (fun _ _ => False.elim)
  exact zero_ne_one ((map_zero PSquare.trace).symm.trans ((s.trace.necessary h).trans hp))

variable [IsSite D]

theorem injection : Function.Injective
    (Γₘ.map (toSheafify D.J U.ext.B) ∘ₗ s.includeB) := by
  have := s.good
  intro x y he
  have locally (X) :
      Locally X (fun _ g => resm _ g ((s.includeB x).app X) =
        resm _ g ((s.includeB y).app X)) :=
    ηm_eq_iff.mp (congrArg (Γₘ.eval X) he)
  apply Prod.ext
  · apply s.trace.injective
    exact Γₘ.ext fun X => Locally.eqm U.ts_sheaf
      ((locally X).mono fun _ _ h => congrArg (fun b => b.val.1) h)
  · obtain ⟨X,hX⟩ := s.nonvoid
    exact of_not_not fun h => hX
      ((locally X).mono fun _ _ a => h (congrArg (fun b => b.val.2) a))

end OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
