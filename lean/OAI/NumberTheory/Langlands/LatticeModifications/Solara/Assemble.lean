module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.RosLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Costs
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Rank
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Standing
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Dawn

/-!
# Assemble pairing against the trace

* Derive slot credentials from the site qualification of any ticket
  and the broad palette's measurement readiness.
* Bill: use the measured changes, per-ticket Cast, and Exchange at each ticket;
  add up.
* Conclude at a station, assuming the needed laws (for the closure).
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open ArithmeticShtukas

open Solo ArithmeticIntersections Arith Supply Wall AG AG.Space TraceCharge
set_option autoImplicit false

open _root_.MeasureTheory Plaza Pair

open ArithmeticShtukas (Multiplier) in
lemma can_branch {I : Type} (U : UFrame I) :
    ∃ (J : Type) (V : UFrame J) (b : U.Branch V) (w : J → ℝ), b.Far w :=
  let m : I → Multiplier := fun _ => ⟨1,zero_lt_one⟩
  ⟨_, _, Draw.after U, Draw.width m, Filter.Eventually.of_forall (Draw.tendsto U m)⟩

private lemma total {ι X G : Type} [Fintype ι] [MeasurableSpace G] {μ : Measure G}
    (b : (X → ℂ) →ₗ[ℂ] ℂ)
    (κ : ℂ) {x : X → ℂ} {p : ι → X → ℂ} {L : ι → G → ℂ}
    (sum : x = ∑ i, p i)
    (integrable : ∀ i, Integrable (L i) μ)
    (term : ∀ i, b (p i) = κ * ∫ g, L i g ∂μ) :
    b x = κ * ∫ g, ∑ i, L i g ∂μ := by
  rw [sum, map_sum, integral_finsetSum _ (fun i _ => integrable i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => term i

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}] [Reamp.{0}]
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight S} {r : Reservoir} {c : Census}

section
open Pair.Illum Exchange Exchange.Borealis
variable [DG.Db.Law] [HaveLocale]

/-- Needed corollary of the season: we need to work with rank readers on
the interior of the mask only, while computing at the mask. -/
def InsideExchange (W : Palace S) (D : Daylight S) (r : Reservoir) : Prop :=
  ∀ {I : Type} {U : UFrame I} {H : Plaza.Station W U}
    {C : Worth.Patch S} {c : Seal.Mode}, H.Season D r c C.area C.Allows →
  ∀ {e : H.spool} (y : H.Y c e) (x : H.X c e)
    {p : H.Pulse} {ψ : y.hall.cat → ℂ} {χ : x.hall.cat → ℂ},
    H.Clear D r true p → H.Cast c p χ →
    Deal.Lit H.bank y.hall ψ →
    Thrift y.O.venue.P H.m (cr ψ) → Thrift y.O.venue.P H.m (ci ψ) →
    ∀ {Ω : Anchor.Plaque S} {L},
      (∀ {R : Anchor.Plaque S},
        (R : Set (Offset S.n k)) ⊆ interior (Ω : Set (Offset S.n k)) → H.Reader D r p y ψ R L) →
      C.Allows (reverse H.P.l Ω) →
      (H.dealAt C.area y x).color H.bank (reverse H.P.l Ω) ψ χ =
        H.κ * ∫ g in (Ω : Set (Offset S.n k)), L g ∂(Offset.Haar S.n k S.b)

end

lemma Widen.caliber {G : Face} {j : ℕ} (L : Widen H G j)
    (deployment : Deployment W c) : Nonempty (Caliber H.g c) :=
  let ⟨k,_⟩ := deployment.equip H.p.toDonor L.ready.ordinary 0
  ⟨k⟩

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]
variable [HaveLocale] [W.Installed] [Payroll W]

section widths

variable {ι : Type} {a : TracePair H ι} (val : a.Valid D r)
variable {G : Face} {j : ℕ}

structure WidthLaw (L : Widen H G j)
    (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  denom : Denom c L.siting
  straight : Straight c L.siting
  silhouette : Moray.Cove H.g H.K H.t G j → RegimeAt D r c L.siting G H.K

section
variable (deployment : Deployment W c) (proxy : Solo.Proxy W c)
include val deployment proxy

lemma WidthLaw.slot {L : Widen H G j} (law : WidthLaw L D r c)
    (fit : (H.p.patch I).Fits ⊤ G H.P.face H.i) (cove : Moray.Cove H.g H.K H.t G j) :
    AtWidth a L D r c where
  fit := fit
  denom := law.denom
  cut := by
    obtain ⟨k⟩ := L.caliber deployment
    exact proxy.cut (L.siting.brief k) L.thin
  regime := law.silhouette cove
  straight := law.straight
  stock i :=
    ⟨(val.solvent i).valid, (val.solvent i).serves.fair.harmonious.stock, (val.solvent i).festival⟩

lemma WidthLaw.x [Nonempty ι] (law : WidthLaw a.X D r c) : AtWidth a a.X D r c :=
  have site := (val.solvent (Classical.ofNonempty : ι)).serves.toSite
  law.slot val deployment proxy site.fitsX (site.gate_side true).toCove

lemma WidthLaw.y [Nonempty ι] (law : WidthLaw a.Y D r c) : AtWidth a a.Y D r c :=
  have site := (val.solvent (Classical.ofNonempty : ι)).serves.toSite
  law.slot val deployment proxy site.fitsY (site.gate_side false).toCove

end

end widths

variable [DG.Db.Law]

section

variable {ι : Type} [Fintype ι] {a : TracePair H ι}

lemma bill (hero : Hero W r D) (inter : InsideExchange W D r)
    (val : a.Valid D r)
    {mode : Seal.Mode} (up : mode.up)
    {s : Settings c a.X} {t : Settings c a.Y}
    {C : Canvas (H.P.l.setting Unit)} {α : State H.g C}
    (xCost : XCost a s mode) (yCost : YCost a t mode C α)
    (change : ∀ i, RankChange a D r i t mode C α) :
    Computation a s t mode C α := by
  intro e y x lit
  refine total _ _ xCost.sum
    (fun _ => integrableOn_ae TracePair.continuous_coefficient.continuousOn .rfl) ?_
  intro i
  have clear := (val.solvent i).x
  have season := hero (val.solvent i).serves up
  have cast : (a.ticket i).station.Cast mode (a.ticket i).pulse (s.pay mode _ (a.marker i)) := by
    rw [xCost.salary i]
    exact (xCost.wins i).maker H.factor
  have exp : (a.ticket i).station.m = mid S :=
    flare_mid (a.ticket i).station.salon
  exact inter (H := (a.ticket i).station) season y x clear cast lit
    (by rw [exp]; exact yCost.gale.thrift_re) (by rw [exp]; exact yCost.gale.thrift_im)
    ((change i).reader val y) val.allows

end

variable [WTBasicAPI H.R] [Oriel.BureauAPI] [Oriel.WhAPI]
    [Pair.Illum.TimeLaw] [TensorMeasured W.bg.N.op]

theorem atStation {ι : Type} [Fintype ι] [Nonempty ι] {a : TracePair H ι}
    (hero : Plaza.Hero W r D) (inter : InsideExchange W D r)
    (prix : Plaza.Prix W r c D) (market : Plaza.LocalMarket W r D)
    (nativity : Nativity W)
    (deployment : Deployment W c) (proxy : Solo.Proxy W c)
    (lx : WidthLaw a.X D r c) (ly : WidthLaw a.Y D r c)
    (rx : Rime c a.X.siting) (ry : Rime c a.Y.siting)
    (val : a.Valid D r) :
    AtStation a D r c := by
  have wx := lx.x val deployment proxy
  have wy := ly.y val deployment proxy
  refine ⟨a.X.caliber deployment, can_branch U, wx, wy, ?_⟩
  intro mode up
  have twinkle := earnTwinkle val up hero
  have x := xCost val up twinkle rx wx prix market nativity
  have y := yCost val up twinkle ry wy
  have ch i s C α := rankChange market val wy i s up C α
  exact ⟨twinkle, x, y, ch, fun s t C α =>
    bill hero inter val up (x s) (y t C α) (fun i => ch i t C α)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
