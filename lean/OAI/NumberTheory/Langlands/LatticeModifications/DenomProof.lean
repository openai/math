module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Denom
public import OAI.NumberTheory.Langlands.Fiscal

/-!
# Denomination proof

Input: payment policy and WT readiness on the gauge.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open AG AG.Space _root_.CategoryTheory DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab WTProgram

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)] [WTProgram R]
  [MarkActionLaws R.p R.k R.n R.E]
  {A : Ordnance S} {σ : Type} [Finite σ] {d : Dial S σ}
  {V : Lab.Venue (orthant σ)} {T : Tariff} {p : (A.alcove d).Bounty V}
  {i : R.I} {j : ℕ}

lemma wide_mark (ib : ∀ e, InjectBound A d i j e) (hp : p.Pays T)
    (v : V.Staffed) (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word) (w) :
    ∑ e ∈ Finset.Iic (S.profile i).dim,
      p.wide i j e (.smooth _) (MarkCH.act _ (made e) (MarkCH.std _ w)) =
      fun Z => p.price i j made Z w := by
  funext Z
  erw [Finset.sum_apply, price_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [(ib e).wide_smooth hp v]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  {c : Census}
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)] [Good (pt s.roster.k)]
  [WTProgram s.roster] [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

omit [Serre.Available] [Reamp] [W.Installed] [Payroll W]
  [ChowBM s.roster.k] [Biv (Space s.roster.k)] [Good (pt s.roster.k)]
  [WTProgram s.roster] [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E] in
lemma Siting.plateBrief (k : Caliber s.g c) : s.P.Brief (beta s.g) s.G s.j k.k c :=
  ⟨s.ready.viable, s.ready.sub, s.ready.ordinary, s.ready.cove.slots, s.ready.cove.pins,
    k.cut, k.cut.fits, k.accept⟩

variable [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChowPointAPI s.roster.k] [ProperCancel (Space s.roster.k)]
  [Solo.Desk W] [Lab.BookLaw] [Price.InitialAPI]
  [Theme.GrowLaw] [CableKit] [BareLaw]
  {D : Daylight S} {r : Reservoir}

open Ordnance.ChartBook.Bounty

theorem Denom.via_payor (pay : Payor W D r c)
    (st : ∀ (k : Caliber s.g c) e,
      WTProgram.State k.d.A (s.P.gauge (beta s.g) s.G) () (mid S) e)
    (ib : ∀ (k : Caliber s.g c) e,
      WTProgram.InjectBound k.d.A (s.P.gauge (beta s.g) s.G) () (mid S) e) :
    Denom c s where
  terminal u := s.ready.viable.duty.actDeck_terminal s.ready.sub s.ready.cove.ne u
  credited k mode _ _ _ _ _ _ _ far fit C α :=
    pay.credit (s.plateBrief k) mode far fit (st k) (ib k) C _ α
  rank_mark k mode _ _ _ _ _ _ _ far fit made chip := by
    have E := s.plateBrief k
    have h := (E.viable.duty.finale far).shot E.ne fit
    exact wide_mark (ib k) (pay.pays E far fit mode)
      (h.ink_src (bareLaw ..)) made chip
  width_mark z k mode made chip :=
    wide_mark (ib k) (pay.paysWidth (s.plateBrief k) z.wide z.act mode)
      ((pay.issued (s.plateBrief k) z.wide z.act).lights mode).staffed made chip

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
