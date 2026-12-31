module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Knit
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Flies
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerBurst
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.VoltDial

/-!
# Calibrating both sets of fees
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

abbrev speed (i) := (P.fee i).pace (I := Course.Year I)

lemma sweep_eq : P.warp.stencil 0 P.speed = P.sweep := by
  apply Stencil.ext _ (funext P.warp_lab)
  funext i; cases i <;> rfl

lemma stencil_eq (j) : (P.rows j).stencil 0 (P.runup j) = P.stencil j :=
  Stencil.ext (P.Q j).ledger.label_zero (funext (P.runup_lab j))

namespace Fits

variable {P} (h : P.Fits b n)
include h

lemma net : P.loom.Net P.warp P.rows := by
  refine ⟨.of_forall (fun j => ⟨rfl, rfl, rfl⟩), ?_⟩
  obtain ⟨l, hl⟩ := h.t.choose_spec.basic.stock.has_heading
  refine ⟨_, Woof.weaving_hire (l := fun y : Course.Year I => l y.2)
    (Woof.sigma_holds _) (Woof.sigma_collects _) (.of_forall fun _ => hl)
    h.large.choose_spec.basic.roles⟩

variable [OpenWater] [HarborCore] [Deposit.BillingLaw]

lemma candles (i j) :
    (P.loom.forge (h.forge i) j).Candles (P.rows j).st (along F P.A (P.υ j)) (head F P.A)
      (P.loom.ray (P.speed i) j) := by
  have w := (h.fits j).window
  have : U.CI := w.ci
  obtain ⟨k, g⟩ := UFrame.CI.exists_tendsto U
  exact (h.aim j).candles w.bills.regular.toRates
    ((h.fee_live i).larger h.wider.le)
    (θ := P.runup j i) (P.runup_eq j i)
    (fun _ _ => ⟨k, g, fun _ e _ =>
      w.candle (h.rate_live i j) (h.reliable j i) (h.fits j).dim.le _ e⟩)

variable [Serre.Available.{0}] [Service] [DepositLaw] [PivotLaw]

lemma ties (i) : P.loom.Ties P.warp P.rows (P.speed i) (fun j => P.runup j i) (h.forge i) :=
  Woof.ties (o := P.lamp) ⟨fun _ _ => Or.inr, fun _ _ _ => Or.inr, fun _ => Or.inr⟩
    (h.echo i) (h.axis i) (fun _ => rfl)
    (.of_forall (h.stocks i)) (.of_forall (h.candles i)) (.of_forall (h.backs i))

lemma tie [Forge.DialLaw] : ∃ t : P.Spine, t.Tied := by
  have hi := h.large.life.polished
  obtain ⟨A, -, -, f, g⟩ := Woof.Net.abacus (B := P.bill) (C := P.row)
    (w := P.loom) (θ := P.speed)
    (η := P.runup) (φ := P.ρ) h.net h.ties hi.toSetup hi.basic
    (.of_forall fun j =>
      let lo := (h.fits j).served.polished
      ⟨lo.toSetup, lo.basic, rfl, P.runup_eq j⟩)
  refine ⟨⟨_, A.ruler⟩, ?_, ?_⟩
  · rw [← P.sweep_eq]
    exact f.calibrated
  · filter_upwards [g] with j z
    rw [← P.stencil_eq j]
    exact z.calibrated

end Fits

theorem tieLaw [Forge.DialLaw] [OpenWater] [HarborCore] [Deposit.BillingLaw]
    [Serre.Available.{0}] [Service] [DepositLaw] [PivotLaw] : TieLaw :=
  ⟨fun h => Fits.tie h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
