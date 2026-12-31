module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber

/-! Page formulas after chamber specialization -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

variable {v : B.R.Place} (s : Specialization v) [s.Good]

include hl

theorem places {f : Profile L.K} (hf : f.mass ≤ w) (x : L.unary.pred X) :
    Jet.PlaceLaws l L.sample .tape w f (B.R.ofN X) (L.D.sub.incl x) s :=
  hl.specLaws.places (port := .tape) hf (wire_core x) s

variable [RankQuotients.{0}] (e : v.Eval) (d : ℝ) (f : Profile L.K)

theorem renders :
    (hl.page f).Renders f.mass
      (WinRead.chamber e s (F := B.R.nInclT) L.D.sub.incl d).sp := by
  intro w hw X x k hx hk
  have j := (hl.places s hw x).eval (hl.lower_code hx) hx w.property hk (-d) 0
  have h : (Jet.Port.tape (L := r)).ev t w = aid _ := rfl
  rw [h, tMap_aid, AF.map_aid, Mor.aid_push] at j
  simp only [WinRead.chamber_sp]
  rw [hl.inclPageJet hw, hl.inclDen]
  change _ = e.atSp _ _ _ (L.D.sub.incl (hl.sections w x)) ⊔ _
  rw [hl.onWires.incl_sections, Place.Eval.atSp, Place.Eval.atSp, Place.Eval.atSp,
    ← (e.Q ..).app_sup]
  apply congrArg
  exact j.symm

theorem travels {p} (hp : p ∈ t.uses) (hv : v.Coprime (B.P.place p)) :
    (hl.page f).Travels f.mass
      (WinRead.chamber e s (F := B.R.nInclT) L.D.sub.incl d).sp p := by
  intro w u hw hu X x
  have j := ((hl.places s hw x).rad hu hp hv (-d) 0).pull
  simp only [WinRead.chamber_sp, Place.Eval.atSp]
  rw [hl.inclPageJet hw, hl.inclPageJet (hw.trans hu)]
  change (e.chamber (-d) 0).pre (B.R.nIncl.map _) _ = _
  rw [← (e.Q ..).app_pre]
  apply congrArg
  exact j

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
