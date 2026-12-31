module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchRedeem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchSpark
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.Token.LatchMonoid

/-!
# Local gate profiles on level wires
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable [TotalOnKit B.R] [HaveResidual] [EvalPointKit B.R] [SlopeTensor B.R]
variable {L : T.Level} [Dial.Normal L] [Rung.Stations L] [L.wires.Laws]

open Transverse Tower.Level

theorem profile (co : L.Compress)
    (h : Strong (fun U : B.R.N.op => r B U.unop))
    (k : L.D.Structured) :
    ProfileMonoid (Token L.wires) := by
  apply Token.profile (W := L.wires) (fun v => {x : L.CompactPt | x.label = v})
    (fun v => ⟨(CompactPt.isCompact_label v).isClosed,CompactPt.isOpen_label v⟩)
    (fun _ => ⟨_,rfl⟩)
  intro v C U s t hv c op sub hs ht
  obtain ⟨δ,hδ,p⟩ := spark co h k c op sub hv
  apply Token.of_small hs ht
  refine ⟨δ,hδ,fun u w hu hw le => ?_⟩
  exact (token_iff (L := L) (Set.indicator_nonneg (fun _ _ => (hu.trans hw).le))).mpr
    (Ticket.of_parcel co (fun m pos =>
      let ⟨X,hx⟩ := h.all_sizes m pos; ⟨X.unop,hx⟩) (p u w hu hw le))

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

