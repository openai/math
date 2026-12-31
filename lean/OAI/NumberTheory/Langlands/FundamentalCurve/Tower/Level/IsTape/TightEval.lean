module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightProj
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactPage
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-! Skid at compact windows and residue. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable [HaveCompactRead] [HaveCanSpec]

lemma skid_eval {v} (hq : q ∈ t.uses) (hv : some q ≠ v) (e : (B.compact v).Eval) (d : ℝ) :
    hl.Skid q ((L.evalRead_tangent v e).good d).obs where
  uses := hq
  renders := hl.renders_eval e d
  travels f := hl.travels_eval e d f hq hv

lemma skid_residue (hq : q ∈ t.uses) (χ : L.CompactPt) (hv : some q ≠ χ.label) :
    hl.Skid q (L.compactCalendar.tangent χ).obs where
  uses := hq
  travels f := Ledger.Page.travels_post (L.compactCalendar.tangent χ)
    (fun d => hl.travels_eval χ.eval d f hq hv)
  renders f := by
    intro w hw X x k hx hk
    exact (L.compactCalendar.tangent χ).term_eq (.var ((hl.page f).jet w x))
      (.sup (.var (hl.ledger.sections w x)) (.var ((hl.page f).den w X)))
      id (Eventually.of_forall fun d => hl.renders_eval χ.eval d f hw hx hk)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
