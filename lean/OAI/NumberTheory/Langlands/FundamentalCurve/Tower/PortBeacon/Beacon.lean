module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SectorCell

/-! Horizontal seed forecasts by normalized length at a germ. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor]

structure PortBeacon (T : Tower B) (S : WireSys B.R.N) where
  ι : Type
  ultra : Ultrafilter ι
  read : ι → ℝ → WinRead S
  heat : ι → ℝ
  pos : ∀ j, 0 < heat j
  tail : ι → T.Z
  k : T.unary.Emb S

variable {T : Tower B} {S : WireSys B.R.N}
    {J : Type} [Finite J] {X : B.R.N}

namespace PortBeacon

open Combinatorics.Langlands

variable (b : T.PortBeacon S)

def heatAt (j) (z : T.Z) := b.heat j * scale z

def lift (j) (z) (x : T.unary.pred X) := b.k (T.D.action.act (z * b.tail j) x)

variable {α β : Type}

def flash (z : T.Z) (s : ℝ) (t : LatExpr (Grid α β))
    (h : α → S.pred X) (v : β → T.unary.pred X) (j : b.ι) : ℝ :=
  let m := b.heatAt j z
  (b.read j (m * s)).voids m t h (fun a => b.lift j z (v a))

def forecast (z : T.Z) (s : ℝ) (t : LatExpr (Grid α β))
    (h : α → S.pred X) (v : β → T.unary.pred X) : ℝ :=
  limUnder (b.ultra : Filter _) (b.flash z s t h v)

structure BeamLaw (e : S.Emb (T.prod J)) (i : J) : Prop where
  fork {X : B.R.N} (x : T.unary.pred X) : e (b.k x) = T.axis i x
  sector (A : T.Atlas) [A.Valid] {X : B.R.N} {α β : Type}
    {V : Profile.Cell T.K} {s : ℝ} {w : NNReal}
    (hs : 0 ≤ s) (hw : (V.layer s).mass = w)
    (t : LatExpr (Grid α β)) (h : α → S.pred X) (v : β → T.unary.pred X) :
    gap ⊤ (t.eval (A.plate i V s w (fun a => e (h a)) v)) =
      A.tape.mult * ∫ z in V, b.forecast z s t h v ∂kappa T.K

end PortBeacon
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
