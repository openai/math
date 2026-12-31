module

public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Stamp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-! Issuing a stamp at a nongeneric point, using clear specialization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

abbrev ClearRep (x : L.Pt) := (L.D.sub.stage false).Specialization x.toPoint

variable {x : L.Pt}

def clearRep (s : ClearRep x) : PointFunctor L.H where
  D := (WireClass.all (R := B.R)).N
  F := s.F
  rightExact := s.rightExact
  rank_bundle A _ := (s.len_eq A).trans (x.toPoint.apply_bundle A)

def Issued (x : L.Pt) : Prop :=
  Nonempty (ClearRep x) ∧
  ∀ s : ClearRep x, (clearRep s).point = x.toPoint ∧ Nonempty (Stamp (clearRep s))

theorem issue [B.Valid] [T.Valid] [HaveSpectrum] [L.H.IsDense] [B.R.Coherent]
    (x : L.Pt) : Issued x := by
  refine ⟨(L.structured.clear x).specialization, fun s => ⟨Point.ext s.len_eq, ?_⟩⟩
  have : LengthComplete (clearRep s).D := inferInstanceAs (LengthComplete B.R.N)
  exact stamp_exists _

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
