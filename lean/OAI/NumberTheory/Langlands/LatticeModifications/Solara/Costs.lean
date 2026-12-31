module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Pairing
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.AtWidth.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Local
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Hero
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Rime
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Nativity
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Prix.Policy
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Bridge

/-!
# Pricing, and earning cost qualifications

* Earn Lit with salary budgets, given HC either on the wire or
  (and if earned) the identity. We use Abbey to earn identity Gale
  for charges in the span of the lauded.
* On X, identify the salary for a ticket marker state with
  the proxy price times √v. This equips it with strong maker credentials.
* Both X and Y salaries have Gale on the wire; on X we use the identity as well.
 -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Solo ArithmeticIntersections Arith Supply Wall AG AG.Space TraceCharge
set_option autoImplicit false

private lemma sum_span {ι M : Type} [Fintype ι] [AddCommMonoid M] [Module ℂ M]
    {P : Set M} (f : ι → M) (h : ∀ i, f i ∈ P) : (∑ i, f i) ∈ Submodule.span ℂ P :=
  Submodule.sum_mem _ fun i _ => Submodule.subset_span (h i)

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}] [Reamp.{0}]
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight S} {r : Reservoir} {c : Census}

section approval

open DG Pair Pair.Illum Exchange.Borealis Exchange.Glacier

variable [Db.Law]
    {G : Face} {mode : Seal.Mode} {e : H.spool}
    {χ : CoreCharge H G mode} {wide : PIT.Qty → Prop}
    (x : Bare e G H.recd mode wide)

omit [VelocityKit] in
lemma salaryLit [TensorMeasured W.bg.N.op] [TimeLaw] (magnetic : Magnetic x)
    (gale : WireGale H G mode χ)
    (hc : H.P.seat.dress.m.wire.HC ∨ IdGale H G mode χ) :
    Deal.Lit H.bank x.hall χ := by
  have chill : Cryos.Chill x.finder.focus χ (mid S) := by
    rcases hc with g|g
    · exact gale.chill g _
    · exact g.1.chill g.2 _
  obtain ⟨_,hz,_,_,_,_,_,_,fits,good⟩ := magnetic
  obtain ⟨_,_,frost⟩ := chill.frost hz
  exact ⟨_,good,_,frost.quotes x.mount x.isOpen x.lens fits⟩

include x in
lemma salarySpan
    (nativity : Nativity W)
    (viable : H.p.Viable) (att : H.P.seat.sys.Attained) (ci : U.CI)
    (ne : G.Nonempty) (fit : (H.p.patch I).Fits ⊤ G H.P.face H.i)
    (span : χ ∈ Submodule.span ℂ {y | H.p.Laud G H.i mode y})
    (gale : WireGale H G mode χ) :
    IdGale H G mode χ ∧ ConstantBora H G mode χ :=
  have ch := nativity.chorus viable att ci ne fit span
  have pair := nativity.returns viable att ci ne fit (.inr ch) x.finder x.mount
  ⟨⟨gale.cloak pair.1,pair.2⟩,pair.1⟩

end approval

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]
variable [HaveLocale] [W.Installed] [Payroll W]

section prices

variable {ι : Type}

omit [AG.Orientation H.R.k] [MarkActionLaws H.R.p H.R.k H.R.n H.R.E]
  [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [ChartChow H.R.k] [HaveLocale] in
lemma Settings.pay_sum {G : Face} {j : ℕ} {L : Widen H G j}
    (s : Settings c L) (mode : Seal.Mode)
    (C : Canvas (H.P.l.setting Unit)) (α : ι → State H.g C) (t : Finset ι) :
    s.pay mode C (∑ i ∈ t, α i) = ∑ i ∈ t, s.pay mode C (α i) := by
  funext Z
  rw [Finset.sum_apply]
  let A := (L.siting.rankProxy G mode H.i s.pad).obj Z
  exact (congrFun (rankSalary_sum L.siting s.caliber mode s.b s.w s.pad α t) A).trans
    (Finset.sum_apply A _ _)

variable {a : TracePair H ι} (s : Settings c a.X) (mode : Seal.Mode)

omit [ChartChow H.R.k] in
lemma marker_salary (i : ι) (denom : Denom c a.X.siting) :
    s.pay mode _ (a.marker i) = H.factor • a.price i s mode := by
  have bridge := Plaza.reward_eq_rankSalary_mark denom s.caliber
    (a.ticket i).station.salon s.far s.proxy.fit mode (a.segment i).v
  have made : (a.ticket i).station.salon.flare.made = created (a.segment i).request :=
    made_salon _ _ _
  rw [made] at bridge
  funext Z
  let A := (a.X.siting.rankProxy H.F mode H.i s.pad).obj Z
  change rankSalary a.X.siting s.caliber mode s.b s.w s.pad _ (a.marker i) A = _
  erw [TracePair.marker, rankSalary_smul, ← bridge]
  rfl

omit [MarkProper H.R.p H.R.k H.R.n H.R.E] in
lemma piece_win [WTBasicAPI H.R] (prix : Plaza.Prix W r c D) (val : a.Valid D r) (i : ι) :
    (a.ticket i).station.Win mode (a.ticket i).pulse (a.lift i) (a.price i s mode) :=
  have good := val.solvent i
  have site := good.serves.toSite
  prix.win_proxy site good.festival (val.outer i) ⟨s.proxy.fit,s.proxy.le⟩ a.X.thin good.x
    (site.top s.caliber) s.far (val.sasque i) mode

lemma piece_cast [WTBasicAPI H.R] (prix : Plaza.Prix W r c D) (val : a.Valid D r)
    (denom : Denom c a.X.siting) (i : ι) :
    (a.ticket i).station.Cast mode (a.ticket i).pulse (s.pay mode _ (a.marker i)) := by
  rw [marker_salary s mode i denom]
  exact (piece_win s mode prix val i).maker H.factor

end prices

variable [DG.Db.Law]
variable {ι : Type} [Nonempty ι] {a : TracePair H ι} (val : a.Valid D r)
    {mode : Seal.Mode} (up : mode.up)

include val up

omit [MarkProper H.R.p H.R.k H.R.n H.R.E] [W.Installed] [Payroll W] in
lemma earnTwinkle (hero : Plaza.Hero W r D) : H.Twinkle mode a.patch.area :=
  have t := (hero (val.solvent (Classical.ofNonempty : ι)).serves up).toTwinkle
  ⟨t.spool, t.x, t.y, t.plays, t.accounts, t.canX, t.canY⟩

lemma payGale {G : Face} {j : ℕ} {L : Widen H G j}
    (rime : Rime c L.siting) (w : AtWidth a L D r c)
    (s : Settings c L)
    (C : Canvas (H.P.l.setting Unit)) (α : State H.g C) :
    WireGale H G mode (s.pay mode C α) :=
  have serving := (val.solvent (Classical.ofNonempty : ι)).serves
  have := serving.ci
  rime.proxy s.caliber up s.far G L.thin w.fit s.proxy.fit s.proxy.le serving.attained C α

variable [Pair.Illum.TimeLaw] [TensorMeasured W.bg.N.op]
    (twinkle : H.Twinkle mode a.patch.area)
include twinkle

lemma yCost (rime : Rime c a.Y.siting) (w : AtWidth a a.Y D r c)
    (s : Settings c a.Y)
    (C : Canvas (H.P.l.setting Unit)) (α : State H.g C) :
    YCost a s mode C α :=
  have g := payGale val up rime w s C α
  ⟨g,fun y => salaryLit (H := H) y (twinkle.canY y) g⟩

lemma xCost [Fintype ι] [WTBasicAPI H.R]
    (rime : Rime c a.X.siting) (w : AtWidth a a.X D r c)
    (prix : Plaza.Prix W r c D) (market : Plaza.LocalMarket W r D)
    (nativity : Nativity W)
    (s : Settings c a.X) :
    XCost a s mode := by
  have g : WireGale H H.F mode (a.xPay s mode) := payGale val up rime w s _ _
  have sumEq : a.xPay s mode = ∑ i, s.pay mode _ (a.marker i) := s.pay_sum mode _ _ _
  have laud (i : ι) : H.p.Laud H.F H.i mode (s.pay mode _ (a.marker i)) :=
    market.laud (H := (a.ticket i).station) (val.solvent i).serves.toSite (val.solvent i).x
      (piece_cast s mode prix val w.denom i)
  have span : a.xPay s mode ∈ Submodule.span ℂ {y | H.p.Laud H.F H.i mode y} := by
    rw [sumEq]
    exact sum_span (P := {y | H.p.Laud H.F H.i mode y})
      (fun i => s.pay mode _ (a.marker i)) laud
  have site := (val.solvent (Classical.ofNonempty : ι)).serves.toSite
  obtain ⟨e⟩ := twinkle.spool
  obtain ⟨x⟩ := twinkle.x e
  obtain ⟨earn,bora⟩ := salarySpan (H := H) x nativity site.viable site.attained site.ci H.nonemptyX
    w.fit span g
  exact ⟨piece_win s mode prix val, fun i => marker_salary s mode i w.denom, sumEq,
    g, earn, bora, fun z => salaryLit (H := H) z (twinkle.canX z) g (.inr earn)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
