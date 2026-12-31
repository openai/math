module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Manor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Outer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Stop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.House.Tested
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Bench readiness
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter _root_.Topology Glaze
open Matrix

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {Q : Vault D L} {g : Gallery L}

namespace Terrace
variable (P : Terrace Q g V)
variable {m n : Machine L.P} {w v : Ctx Noise} {E F : Clear U R}

variable [U.CI] [SurfaceTheorem]
variable [T2Space G] [CompactSpace G] [PriceTheorem] [OnClock D] [NozzleAPI] [ChargeTensorAPI]

lemma manor_clear {α : P.cuts w E} (h : (P.manor.hall w E).Seen α) :
    P.rack.IsClear α := by
  let F := (amber (last V U) R).toAF
  have i : Isometry (fun x : Sb (P.rack.room w E) => F.sub x) :=
    isometry_iff_dist_eq.mpr fun _ _ => by
      rw [Sb.dist_eq,Sb.dist_eq]
      exact (AF.scales_one_iff.mpr ⟨amber_exact ..,amber_len _ _⟩).sbDist_eq ..
  have c : IsClosed {x : Sb (F (P.rack.room w E)) | ClearCut x} :=
    i.isClosedEmbedding.isClosed_range
  exact closure_minimal (fun _ p => by
    obtain ⟨_,B,T,_,rfl⟩ := p
    exact P.clear_see B T) (c.preimage
      (P.rack.roomIso w E).inv.continuous_push) h

def rig (pair : P.manor.Pair) : Rig M P.rack :=
  ⟨pair,(P.manor.stage pair).Regular,(P.manor.stage pair).g⟩

lemma ready [GrowthTheorem] {pair} (t : P.manor.Tested pair) :
    Ready (r := P.rig pair) Q.π (P.built.horizon t) P.bench where
  shift := P.shift
  valid x p y c d hc := (P.seat_hard x p y c d hc).valid
  clear := by
    intro w E α a
    exact P.manor_clear (w := w) (E := E) (Parlor.Clear.seen a)
  here w E d x h := by
    obtain ⟨φ,s⟩ := P.exists_score h E
    exact ⟨(P.batch_hard h E).valid, φ, s, P.licensed ⟨d,h,s⟩⟩
  opp w E d d' x h h' op φ ψ s s' := by
    intro a b ca cb hab fa fb ga gb t z hz ε he
    exact Parlor.stop (P := P.room w E) Q.residence (P.licensed ⟨d,h,s⟩)
      (fun hx => P.bounce h h' op hx s s' hz) ca cb hab t fa fb ga gb he

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
