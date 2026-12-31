module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Porthole
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SectorCell

/-! # Sector mean via tape (to be proved using vertical cohomology) -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Combinatorics.Langlands
open _root_.MeasureTheory Tower

class HaveSectorMean : Prop where
  sector
    [StageCore]
    {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    (P : T.Port y i) (A : T.Atlas) [A.Valid] [A.Unit] {w : NNReal}
    {α β : Type} (h : α → (T.prod J).pred X) (v : β → T.unary.pred X)
    {V : Profile.Cell T.K} {s : ℝ}
    (hw : (V.layer s).mass = w) (hh : ∀ a, (T.const y).mem (h a))
    (sub : V ≤ P.U) (hs : 0 ≤ s) (t : LatExpr (Grid α β)) :
    gap ⊤ (t.eval (A.plate i V s w h v)) =
      ∫ ζ in (P.addr ⁻¹' V),
        (P.read ζ s).voids 1 t h (fun b => T.axis y (v b)) ∂P.law

end OAI.NumberTheory.Langlands.FundamentalCurve
