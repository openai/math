module

public import OAI.NumberTheory.Langlands.LatticeModifications.Carnival
public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceRegalia
import OAI.NumberTheory.Langlands.Stock.StockSplit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Tracks.Spoke
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-! # Billboard patronage -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
open DG Calibration

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [CastLaw] [CanvasLaw] [Db.Law] [RideLaw] [Law.Calc] [Law.PortCriterion]
  [Rollout.Tools]
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  [AllLengths N] [PanelLitAPI N] [LocalAPI N]

section
variable [Serre.Available.{0}] [F.U.CI]
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    {W : ∀ i, Stock A (M.bench i).S}
    {k : Bench.Cart M.bench N}
    {l : Bench.Binding M.bench W}
    {r : TFun N A}
    (w : k.Regalia l r)
    (o : F.Open)
    {b : ℕ} (v : F.bill.Production L b)
    {R : Stock.Step F.U W w.measured}
    {z : R.stock.A.Zoom (len _)}
    {n : F.Liner (l.setting F.U)} {f : (n.board L m).Ready}

include o v

theorem Headline.patron {p e} (t : n.Tracks)
    (h : (headline l R z n f).Billboard p e) :
    F.Patron k L m (e.restrict (r.seq (F.U.rankedDiagT A))) := by
  let := v.rich.finite

  exact ⟨o, carnival o v h r w.rote w.aligned,
    t.voice v.valid, Lab.Venue.staffed (v.valid.bench m)⟩

include w in
theorem patExists [ZoomKit] [Stock.StepLaw] [ScreenLaw] [RankCoinLaw]
    (y : F.Lined (l.setting F.U)) : ∃ e, F.Patron k L m e := by
  let := w.sound
  let R := Stock.step F.U W w.measured
  obtain ⟨z⟩ := R.stock.zoom_dim R.scales
  obtain ⟨n,t⟩ := y R.stock.screen_split
  obtain ⟨f⟩ := Headline.ready (m := m) v t
  obtain ⟨_,_,h⟩ := Headline.billboard R z f v o t
  exact ⟨_, Headline.patron w o v t h⟩

end

theorem regaliaLaw [ZoomKit] [Stock.StepLaw] [ScreenLaw] [RankCoinLaw] :
    RegaliaLaw N where
  patron c _ := by
    obtain ⟨_,_,_,_,_,_,_,_,w,y⟩ := c.rank
    obtain ⟨_,v⟩ := c.production
    exact patExists w c.open' v y

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
