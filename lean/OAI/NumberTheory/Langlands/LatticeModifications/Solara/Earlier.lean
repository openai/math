module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.AtWidth.Window
public import OAI.NumberTheory.Langlands.ChargePull

/-!
# Pullback to an earlier palette

Suppose the path comparison composes with the proxy to give the proxy.
Then we can read even the earlier measured operand with these Settings.
 -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Solo ArithmeticIntersections Arith Supply Wall AG AG.Space TraceCharge
set_option autoImplicit false
open _root_.CategoryTheory DG

private lemma receipt
    {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
    {A : DGCat.{0}} [Stable A] {F : A ⟶ K.cat} {r μ χ}
    (h : K.RecallsAt F.h.obj r μ χ) : IsCharge (C := A.triCat) χ := by
  obtain ⟨ν, hc, -, g⟩ := h.priced
  have s : r • F.pull ν = χ := funext g
  rw [← s]
  intro _ _ _ t
  simp only [Pi.smul_apply, hc.pull F t, smul_add]

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}] [Reamp.{0}]
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight S} {r : Reservoir} {c : Census}
variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]
variable [W.Installed] [Payroll W]

variable {G : Face} {j : ℕ} {L : Widen H G j}
    (s : Settings c L) (mode : Seal.Mode)
    (C : Canvas (H.P.l.setting Unit)) (α : State H.g C)

omit [AG.Orientation H.R.k]
  [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E]
  [ChartChow H.R.k]

lemma Settings.earlier (d : Denom c L.siting) (E : Face) (i : H.p.SeatPad U)
    (g) (compose : g ≫ H.p.rankProxy mode G L.broad H.i s.pad =
      H.p.rankProxy mode E L.broad i s.pad) :
    g.pull (s.pay mode C α) =
      rankProxySalaryAt L.siting E s.caliber mode s.b s.w i s.pad C α := by
  have h := receipt (d.credited s.caliber mode s.far s.proxy.fit C α)
  have e := h.pull_comp g (H.p.rankProxy mode G L.broad H.i s.pad)
  erw [compose] at e
  exact e.symm

omit [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] in
lemma Settings.smul_pay (z : ℂ) :
    s.pay mode C (z • α) = z • s.pay mode C α := by
  funext X
  let Y := (H.p.rankProxy mode G L.broad H.i s.pad).h.obj X
  exact congrFun (rankSalary_smul L.siting s.caliber mode s.b s.w s.pad z α) Y

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
