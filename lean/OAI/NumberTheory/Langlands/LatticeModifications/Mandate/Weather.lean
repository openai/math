module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Plot.Powder
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Vetting
public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Spicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Procession

/-!
# Economic activation

An actual year and approved plot provide engagement of the joint
PIT poses. This allows vetting the economy, certifying both yaw
compatibilities simultaneously. Independently, the packed tape provides
a worthy joint parade which, displayed at this summit, feeds
the Worth service with this paint schedule and gives us the economy.

Here we certify the application is in order (`Year.Ready`); both
provisions need only one `f` and one `Engaged`; session-specific
insurance then concerns this exact checklist. In particular, all
arrangements are at the **same** wheel, pose, summit, terrain.
We reduce powder to four appointments (Worth economy,
warranty, yew, plane). These will be exercised in
`Commission`.

On seasoning: at our head we have only essentially one glyph
(of the site's spire). The chosen crown is census accepted and
fits the exact tag. Hence both wind and savory conditions are
provable site-locally given overall Spicy licensing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}

section
variable {q : Plot P} {c : Census} {g : Sovereign}
  (h : q.Approved c g) (p' : P.Good)
include h p'

omit p' in
lemma Plot.Approved.rational : P.s.Rational := by
  let a := q.T.path.air
  have v : a.Valid := EaglePath.Valid.air h.path
  intro j
  obtain ⟨i,rfl⟩ := a.panel.surjective j
  refine ⟨(a.fan.b i : ℚ) / a.fan.W, ?_⟩
  rw [← v.panel_speed]
  unfold Fan.speed
  push_cast
  rfl

private lemma Plot.Approved.wind : Iris.Wind q.e.toAirspace q.e.P (Iris.broadcast S c) :=
  Iris.broadcast_wind h.head.accepted p'.pos_totalDim h.rational p'.sane h.head.fits _

omit p' in
lemma Plot.Approved.savory (sp : Dispatch.Spicy l) (hc : c.Basic) :
    Dispatch.Savory P.s q.e.P (Allows c P) :=
  sp.savory hc h.head.accepted
    (EaglePath.Valid.ordinary h.path) h.head.fits h.head.funded rfl fun D k ok fit fund _ =>
    ⟨⟨q.H.neutral,D,k⟩,⟨fund,fit,ok⟩,rfl⟩
end

open Lander Author Ministry PIT Peak Clerk Lighthouse
open scoped Ac

namespace Year

open CategoryTheory.Langlands

variable [GenericKit.{0}] [VelocityKit.{0}]
  {A : Ac.{0}} [Tensor A] {E : Costumer A} {s : Script} {T : Plate l E s}
  {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {V : Vocalist R p C} {x : Tape T V.vox}
  {I : Type} {U : UFrame I} {b : Album x U}

/-- Checklist, prior to Treasury and Worth economy. -/
structure Ready (a : Year b P) (q : Plot P) (c : Census) (g : Sovereign) : Prop where
  matinee : a.Matinee c
  approved : q.Approved c g
  outlook : q.Outlook
  turn : Worth.Turn P.t P.F q.e P.feather.paint
  savory : Dispatch.Savory P.s q.e.P (Allows c P)
  vetted : (q.Q a.cab).Vetted (Allows c P)
  display : ∃ f, (a.still.parade b.H f).Display a.cab.wheel a.d a.cab.Z

variable {a : Year b P} {q : Plot P} {c : Census} {g : Sovereign}

lemma Matinee.ready [Bunker.EstateAPI l.ground]
    (ha : a.Matinee c) (hq : q.Approved c g)
    (sp : Dispatch.Spicy l) (vet : Vetting b.H V.vox)
    (hc : c.Basic) (rg : g.Reigns) (vg : g.Vantage)
    (cv : T.win.Civil) (warm : T.Warm (b.H.ore S))
    (stock : x.Stock b.H) {dim} (lic : x.Licenses b.H (c.emblem l) dim) :
    a.Ready q c g := by
  have o := hq.outlook ha.good rg vg
  obtain ⟨f, eng⟩ := ha.toLive.engaged hq o warm lic
  have pr := Still.ready (a := a.still) stock eng.booked eng.wages eng.fits
  exact ⟨ha,hq,o,ha.good.turn eng.eagle rfl,hq.savory sp hc,
    vet.vetted (v := a.stay) (lit := b.lit) eng cv a.gates
      (fun _ => Allows.honest ha.good),
    f, Still.display a.stay pr eng.sub eng.slots (knobs U)⟩

variable [Serre.Available.{0}]

lemma Ready.issue [TreasuryKit] [AuraKit] [Wizard] (y' : a.Ready q c g)
    (econ : (q.Q a.cab).Economy P.feather.paint q.σ.Selected (Allows c P))
    (warranty :
      (q.Q a.cab).Receives P.feather.paint q.σ.Selected (Allows c P) →
      Aura (q.Q a.cab) P.feather.paint →
      Iris.Warranty (Iris.broadcast S c) a.cab q.e)
    (yew : Bay.YewLaw a.cab.wheel a.cab.D a.cab.Z)
    (plane : Bay.PlaneLaw a.cab.wheel a.cab.D a.cab.Z) :
    q.Powder a.cab c := by
  have h := y'.matinee.good
  have p := y'.approved
  have r := TreasuryKit.receives y'.vetted econ
  have grant : Clerk.Grant (q.Q a.cab) P.feather.paint q.σ.Selected :=
    ⟨r.bank,a.cab.hue _ h,r.funded,r.vetted.operating.aboard,r.pin,rfl,rfl,r.ci,p.pos⟩
  have u := AuraKit.gives grant
  exact ⟨h,p.head,p.path,p.pos,y'.outlook,y'.turn,r,grant,u,
    Wizard.parity y'.matinee.start.wealth y'.matinee.ci r.bank u r.operational.stable,
    p.wind h,warranty r u,yew,plane⟩

end Year
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
