module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.MarkerThriftAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Local
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Nativity
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Denom
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Rime
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Niche

/-!
# Verifying marker thrift

As used here: we want decay and probe credentials (`Gale`) at the marker.
At an appropriate rich slot, we can identify the ingredient with a salary;
we then get the bound for the marker itself by `Rime`. See also how this gives
two credentials (one Gale as well as, given a mount, another one where we
also know the HC property).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space DG TraceCharge

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} [Db.Law]
  {I : Type} {U : UFrame I} (H : Station W U)
  {D : Daylight S} {r : Reservoir} {G : Face} {mode : Seal.Mode}

variable {H} in
lemma Site.markerAward (site : H.Site D r) (nat : Nativity W)
    (ne : G.Nonempty) (fit : (H.p.patch I).Fits ⊤ G H.P.face H.i)
    {χ : (H.p.chapel G H.i mode).C.Obj → ℂ} (laud : H.p.Laud G H.i mode χ)
    (gale : Cryos.Gale H.star mode H.p.ask G H.P.face H.i H.P.seat.dress.m.wire χ (mid S)) :
    H.MarkerAward G mode χ := by
  rw [← flare_mid H.salon] at gale
  refine ⟨laud, gale, ?_⟩
  intro x _ k
  exact nat.returns site.viable site.attained site.ci ne fit (.inl laud) x k

variable [HaveLocale] [W.Installed] [Payroll W]
  [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]

/-- Local consequence of the Rime and Denom policies. -/
def MarkerStanding (c : Census) : Prop :=
  ∀ {G n B} (ready : SlotReady H.pulp H.g G n B),
    let s : Siting W := ⟨H.pulp, H.g, G, n, B, ready⟩
    Denom c s ∧ Rime c s

namespace MarkerStanding

variable {H} {c : Census}
  {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
  {d : Diadem H.g} {κ : Crown d}
  {n : ℕ} {B : Set S.clock.Color}

lemma salary (st : H.MarkerStanding c)
    (ready : SlotReady H.pulp H.g G n B) (top : H.Top c d κ) (far : b.Far w)
    {i : H.p.SeatPad U} (fit : (H.p.patch I).Fits ⊤ G H.P.face i)
    (mode : Seal.Mode) (p : H.Pulse) (v : ℝ) :
    let s : Siting W := ⟨H.pulp, H.g, G, n, B, ready⟩
    Rime c s ∧ ∃ k : Caliber s.g c, ∃ C α,
      rankSalary s k mode b w i C α =
        v • reward H.pulp H.salon (beta H.g) G n κ mode b w i p.v := by
  intro s
  obtain ⟨denom, rime⟩ := st ready
  let k : Caliber s.g c := ⟨d, κ, top.cut, top.accept⟩
  let α := mark H.g H.salon.flare.made (fanChip p.v H.pulp.l)
  refine ⟨rime, k, _, (v : ℂ) • α, ?_⟩
  erw [rankSalary_smul, Complex.coe_smul]
  exact congrArg (v • ·) (reward_eq_rankSalary_mark denom k H.salon far fit mode p.v).symm

private lemma at_rich (st : H.MarkerStanding c) (nat : Nativity W) (site : H.Site D r)
    (ready : SlotReady H.pulp H.g G n B)
    (ne : G.Nonempty) (fit : (H.p.patch I).Fits ⊤ G H.P.face H.i)
    (top : H.Top c d κ) (far : b.Far w) (up : mode.up) (p : H.Pulse) (v : ℝ) :
    let χ := v • reward H.pulp H.salon (beta H.g) G n κ mode b w H.i p.v
    H.p.Laud G H.i mode χ → H.MarkerAward G mode χ := by
  intro _ laud
  refine site.markerAward nat ne fit laud ?_
  have := site.ci
  obtain ⟨rime, k, C, α, eqn⟩ := st.salary ready top far fit mode p v
  have gale := rime.earns k up far fit site.attained C α
  rw [eqn] at gale
  exact gale

variable [ChartChow H.R.k]

theorem markerThrift (st : H.MarkerStanding c) (prize : Prize W r c D)
    (market : LocalMarket W r D) (nat : Nativity W) : H.MarkerThrift D r c where
  x {_ p _ _ _ _ _ _ mode} premium clear top far up v :=
    st.at_rich nat premium.toSite (premium.toSite.slotX premium.basisX) H.nonemptyX
      premium.toSite.fitsX top far up p v
      (market.laud premium.toSite clear (prize.maker premium clear top far mode v))
  y {_ p _ _ _ _ _ _ mode} fares clear top far up v :=
    st.at_rich nat fares.toSite (fares.toSite.slotY fares.basisY) H.nonemptyY
      fares.toSite.fitsY top far up p v
      (market.laudY fares.toSite clear (prize.makerY fares clear top far mode v))
  slim {_ _ p _ _ _ _ _ _ mode v} site o thin clear top far up := by
    intro _ maker
    refine site.markerAward nat H.nonemptyX site.fitsX (market.laud site clear maker) ?_
    have := site.ci
    obtain ⟨rime, k, C, α, eqn⟩ := st.salary
      (site.slot o.cove o.pad o.wide) top far (o.fit site) mode p v
    have gale := rime.thin k up far H.F thin (o.fit site) site.attained C α
    rw [eqn] at gale
    exact gale
  proxy {_ _ _ p _ _ _ _ _ _ mode v} site o proxy thin clear top far up := by
    intro _ maker
    refine site.markerAward nat H.nonemptyX site.fitsX (market.laud site clear maker) ?_
    have := site.ci
    obtain ⟨rime, k, C, α, eqn⟩ := st.salary
      (site.slot_broad o.cove o.broad o.wide) top far proxy.fit mode p v
    have gale := rime.proxy k up far H.F thin site.fitsX proxy.fit proxy.le site.attained C α
    rw [eqn] at gale
    exact gale

end MarkerStanding
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
