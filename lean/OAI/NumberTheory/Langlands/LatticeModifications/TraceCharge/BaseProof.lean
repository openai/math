module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeRegime
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.WideProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Mesa.Spec
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.OpenOpera

/-! # Activating regime -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission Oriel _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  {D : Daylight S} {r : Reservoir} {c : Census}
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  [HaveLocale] [DayLaw] [Solo.Desk W]
  (payor : Payor W D r c) (mesa : Mesa W D r c)
  (civil : ∀ k : Caliber s.g c, Civil k.d.A (s.P.gauge (beta s.g) s.G))

include payor mesa civil

lemma rankLaw (k : Caliber s.g c)
    {mode : Seal.Mode} (up : mode.up)
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
    (far : b.Far w) (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    RankLaw D r c s k mode b w i C α := by
  have pay := payor.pays (s.brief k) far fit mode
  have staff := Siting.staff fit mode
  refine ⟨((civil k).backs _ C α pay staff).isCharge, ?_⟩
  intro Q t p Y st v o punch x hx y hy
  obtain ⟨_,al⟩ := st.salon.valid.ready v
  obtain ⟨a,ha⟩ := Set.nonempty_Ioo.2 ((t.salon p Y).pantry.rate_pos D s.K)
  have code := ribbon_code (t.salon p Y).flare s.P.vol⁻¹ y
  rw [Complex.ofReal_inv, ← div_eq_inv_mul] at code
  rw [← code]
  refine (civil k).gala pay staff t v _ _ _ (made_salon t p Y) _ y ?_ C α
  intro e he state a
  exact mesa.trace (s.brief k) s.panel far fit punch al ha up
    st.fest.amber (resonates st.salon _ _) (s.P.l.trace_average Unit).toBalanced
    he state hx hy a

lemma regime [ReceptionAPI] [BookLaw] [SealLaw]
    (state : Union.Republic W D r) (ward : Locker.Armoire s.g r) :
    Regime D r c s := by
  have op := opera s payor.port state ward
  exact {
    toOpera := op
    width z k := widthLaw payor.toWidthPayor z k (civil k) op
    rank k := rankLaw s payor mesa civil k
  }

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
