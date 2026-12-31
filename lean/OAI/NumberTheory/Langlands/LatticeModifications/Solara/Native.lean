module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Costs
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.MarkerThriftAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Bridge

/-!
# The marker cases at native palettes

At the full palette, the piece-measurement is the native marker charge
at X. We can also use, as the Y input, the marker state for any
cleared Y pulse of one of the tickets. In this latter case Y, like
X, can be paid through acceleration even without a neutral HC premise.
 -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Solo ArithmeticIntersections Arith Supply Wall AG AG.Space TraceCharge
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}] [Reamp.{0}]
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight S} {r : Reservoir} {c : Census}
variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]
variable [HaveLocale] [W.Installed] [Payroll W]

variable {ι : Type} {a : TracePair H ι} {mode : Seal.Mode}

abbrev TracePair.markAt (a : TracePair H ι) (i : ι)
    (f : S.FanMap) : State H.g (.smooth _) :=
  (H.factor : ℂ) • mark H.g (created (a.segment i).request) (Plaza.fanChip f H.P.l)

private lemma salary_eq_reward {G : Face} {j : ℕ} {L : Widen H G j}
    (w : AtWidth a L D r c) (i : ι)
    (s : Settings c L)
    (eq : L.broad = G) (same : s.pad = H.i)
    (up : mode.up) (f : S.FanMap) :
    s.pay mode _ (a.markAt i f) = H.factor •
      Plaza.reward H.pulp (a.ticket i).station.salon (Filigree.beta H.g)
        G j s.caliber.k mode s.b s.w H.i f := by
  unfold Settings.pay
  rw [same, same_salary _ _ w.cut w.fit]
  have fit : (H.p.patch I).Fits ⊤ L.broad H.P.face H.i := by rw [eq]; exact w.fit
  suffices ∀ (G₀ : Face), L.broad = G₀ →
      rankSalaryAt L.siting G₀ s.caliber mode s.b s.w H.i _ (a.markAt i f) =
        H.factor • Plaza.reward H.pulp (a.ticket i).station.salon (Filigree.beta H.g)
          G₀ j s.caliber.k mode s.b s.w H.i f from this G eq
  rintro _ rfl
  refine (w.straight.rank s.caliber up s.far fit _ _).trans ?_
  have h := Plaza.reward_eq_rankSalary_mark w.denom s.caliber (a.ticket i).station.salon
    s.far fit mode f
  have made : (a.ticket i).station.salon.flare.made = created (a.segment i).request :=
    made_salon _ _ _
  rw [made] at h
  rw [TracePair.markAt, rankSalary_smul, ← h]
  rfl

/-- The piece charge is exactly the X charge of Premium
when taking native X settings. -/
lemma markerX (w : AtWidth a a.X D r c) (i : ι)
    (s : Settings c a.X)
    (eq : a.X.broad = H.F) (same : s.pad = H.i) (up : mode.up) :
    s.pay mode _ (a.marker i) =
      H.factor • (a.ticket i).station.price mode (a.ticket i).pulse
        s.b s.w s.caliber.d s.caliber.k :=
  salary_eq_reward w i s eq same up _

/-- On Y too, this marker state measures exactly the ticket-station
marker charge, for any fan. -/
lemma markerY (w : AtWidth a a.Y D r c) (i : ι)
    (s : Settings c a.Y)
    (eq : a.Y.broad = H.G) (same : s.pad = H.i) (up : mode.up)
    (p : H.Pulse) :
    s.pay mode _ (a.markAt i p.v) =
      H.factor • (a.ticket i).station.priceY mode p
        s.b s.w s.caliber.d s.caliber.k :=
  salary_eq_reward w i s eq same up _

/-- Thus also on Y we can use identity acceleration.
Uses MarkerThrift and Nativity at the Day. -/
lemma earnsY [DG.Db.Law]
    (w : AtWidth a a.Y D r c) (i : ι)
    (s : Settings c a.Y)
    (eq : a.Y.broad = H.G) (same : s.pad = H.i) (up : mode.up)
    (nativity : Nativity W)
    (marker : (a.ticket i).station.MarkerThrift D r c)
    (fares : (a.ticket i).station.Fares D r a.patch)
    (twinkle : H.Twinkle mode a.patch.area)
    {p : H.Pulse} (clear : (a.ticket i).station.Clear D r false p) :
    IdGale H H.G mode (s.pay mode _ (a.markAt i p.v)) ∧
    ConstantBora H H.G mode (s.pay mode _ (a.markAt i p.v)) := by
  rw [markerY w i s eq same up p]
  have site := fares.toSite
  have h := marker.y fares clear (site.top s.caliber) s.far up H.factor
  obtain ⟨e⟩ := twinkle.spool
  obtain ⟨y⟩ := twinkle.y e
  apply salarySpan (H := H) y nativity site.viable site.attained site.ci H.nonemptyY w.fit
    (Submodule.subset_span h.laud)
  have g := h.gale
  rw [show (a.ticket i).station.m = _ from Plaza.flare_mid (a.ticket i).station.salon] at g
  exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
