module

public import OAI.NumberTheory.Langlands.LatticeModifications.RankCoinLaw.RankCoin
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Billboard.LitBoard
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding.Tassel
public import OAI.NumberTheory.Langlands.Stock.Step.RoteStep
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Placard
import OAI.NumberTheory.Langlands.StockWave

/-!
# Rank billboard

The variant of the lit theorem with the assumptions at annual
observations. Ignition simultaneously for every external actor
with year rote.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
open DG Calibration

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] [Db.Law]
  {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {W : ∀ i, Stock A (M.bench i).S} {d : ∀ i, (W i).F.Scales 1}
  (l : Bench.Binding M.bench W)
  (R : Stock.Step F.U W d)
  (z : R.stock.A.Zoom (len _))
  (n : F.Liner (l.setting F.U)) (f : (n.board L m).Ready)

local notation "P" => F.U.ranked (fun _ => A)

abbrev headline : F.Prompt L m (P).cat :=
  n.placard (l.tassel R z) f

namespace Headline
local notation "q" => headline l R z n f

theorem valid (o : F.Open) (t : n.Tracks) : (q).Valid :=
  ⟨o,t,l.good R z,.inl fun _ _ a => R.stock.stored.supports_top a⟩

variable {l n} {b : ℕ} (v : F.bill.Production L b) [F.U.CI]

include v in
omit [Abel A] [Measured A] [TensorMeasured A] in
theorem ready [CanvasLaw] [CastLaw] [RankCoinLaw] [∀ i, (W i).Sound]
    (t : n.Tracks) :
    Nonempty (n.board L m).Ready :=
  t.board (RankCoinLaw.complete F.U l) v

include v in
theorem billboard [ScreenLaw] (o : F.Open) (t : n.Tracks) :
    ∃ p e, (q).Billboard p e :=
  Liner.billboard (valid l R z n f o t) v z.coherent

variable {R z f}
    {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    [AllLengths B] [PanelLitAPI B] [LocalAPI B] [Law.Calc]
    [Law.PortCriterion] [CanvasLaw] [CastLaw]
set_option backward.isDefEq.lazyProjDelta false

include v in
theorem lit {p e} (h : (q).Billboard p e)
    (r : TFun B A) (w : ∀ x, len A (r x) = len B x)
    (t : ∀ i, (W i).A.Rote r) {x} (hx : x ∈ L.tube) :
    Calibration.Lit (e.action.restrict (r.seq (F.U.rankedDiagT A))) ((F.venue L m).P.price x) :=
  h.lit v.valid
    ⟨_,R.stock.cloudy z R.scales p h.rise.some⟩ (r.seq (F.U.rankedDiagT A))
    (fun x => ((F.U.rankedDiag_scales A).len_eq (r x)).trans (w x))
    ((R.rote r t).real z R.stock.essSurj)
    hx

end Headline
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
