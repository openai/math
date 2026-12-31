module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Standing
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Gala
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.WideLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Receiving

/-! # Single-plaque bonus -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission Oriel _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
lemma ribbon_code {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
    (j : (g.shape g.base).Flare) (r : ℝ) (y : ℚ) :
    (ribbon j r y : ℂ) = r * priceCode (mid S) y := by
  rw [ribbon, priceCode, half j]
  push_cast
  ring

variable
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  {D : Daylight S} {r : Reservoir} {c : Census}
  {s : Siting W}
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  [HaveLocale] [DayLaw] [Solo.Desk W]

variable
  [ReceptionAPI] [BookLaw] [SealLaw]
  (w : WidthPayor W D r c)
  (z : Visit s) (k : Caliber s.g c)
  (civil : Civil k.d.A (s.P.gauge (beta s.g) s.G))
  {mode : Seal.Mode}
include w civil

lemma bonus (up : mode.up)
    {Q} {t : Locker.Request Q} {v o}
    (pay : paid D r s t v o)
    {x : z.foyer.seed} (hx : Oriel.Ordinary x)
    {y} (hy : 0 ≤ y)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    z.foyer.bonus mode x o y (z.salary k mode C α) =
      priceCode (mid S) y * note t v C α := by
  obtain ⟨p,Y,st,clear⟩ := pay
  obtain ⟨_,al⟩ := st.salon.valid.ready v
  obtain ⟨a,ha⟩ := Set.nonempty_Ioo.2 ((t.salon p Y).pantry.rate_pos D s.K)
  obtain ⟨_,recp,mem⟩ :=
    w.reception (s.brief k) s.panel z.wide z.act clear al ha up
  obtain ⟨_,pay⟩ := recp.pays
  have code := ribbon_code (t.salon p Y).flare 1 y
  rw [Complex.ofReal_one, one_mul] at code
  rw [← code]
  refine civil.gala pay (z.staff mode) t v _ _ _ (made_salon t p Y) 1 y ?_ C α
  intro e he state a
  exact ReceptionAPI.trace st.fest.amber (resonates st.salon _ _) recp
    (s.P.l.trace_average Unit).toBalanced he state mem hx hy a

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

