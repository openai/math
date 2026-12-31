module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.PageArc
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcMetric

/-! The generic arc on a tape of the tower -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}

open TimeGroup

@[instance_reducible]
def pages (d : L.Z → ℝ) := hl.page (Ledger.asProfile d)

theorem pages_eq (f : Profile L.K) : hl.pages f = hl.page f :=
  congrArg hl.page (Ledger.asProfile_apply f)

def tapeArc : Arc L.unary hl.wire L.Z :=
  Ledger.arc hl.pages

theorem tapeArc_wCut (f : Profile L.K) (w) (x : L.unary.pred X) :
    hl.tapeArc.wCut w f x = hl.jet w f x := by
  change (hl.pages f).jet _ _ = _
  rw [hl.pages_eq]; rfl

theorem tapeArc_kernel (f : Profile L.K) (w) :
    hl.tapeArc.kernel w f = hl.kernel w f := by
  change (hl.pages f).K _ = _
  rw [hl.pages_eq]; rfl

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

variable {f g : Profile L.K}

theorem tapeReady (hf : f.mass ≤ w) : hl.tapeArc.Ready (kappa L.K) w f :=
  Ledger.ready hl.pages
    (by intro a; rw [hl.pages_eq]; exact hl.holds_page _)
    (by intro _ _ _ h h'; rw [hl.pages_eq, hl.pages_eq]; exact fun x => hl.page_restrict h h' x)
    hf

theorem dist_jet (hf : f.mass ≤ w) (hg : g.mass ≤ w) (x : L.unary.pred X) :
    dist (hl.jet w f x) (hl.jet w g x) ≤
      t.mult * dist f g * (L.unary.mass X - rk x) := by
  rw [← hl.tapeArc_wCut, ← hl.tapeArc_wCut, Profile.dist_eq]
  exact (hl.tapeReady hf).dist_wCut_date_le (hl.tapeReady hg) _

theorem dist_kernel (hf : f.mass ≤ w) (hg : g.mass ≤ w) :
    dist (hl.kernel w f) (hl.kernel w g) ≤ t.mult * dist f g := by
  rw [← hl.tapeArc_kernel, ← hl.tapeArc_kernel, Profile.dist_eq]
  exact (hl.tapeReady hf).dist_kernel_le (hl.tapeReady hg)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
