module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.EntryProof
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.StageProof
import OAI.NumberTheory.Langlands.LatticeModifications.Traverse

/-! # Across walks onto proxy measurements -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission Oriel _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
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
  (payor : Payor W D r c) (mesa : MesaSlim W D r c)
  (civil : ∀ k : Caliber s.g c, Civil k.d.A (s.P.gauge (beta s.g) s.G))
  {G₀ : Face} {K : Set S.clock.Color}
  (th : s.P.Thin G₀ s.G)
  (cov : Cove s.g K s.P.t G₀ s.j)
  (permit : WalkPermit W D r)
  (base : Regime D r c s)

include payor mesa civil th cov permit base

lemma proxy (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {w : J → ℝ} {i j : s.P.SeatPad U}
      (far : b.Far w) (fit : (s.P.patch I).Fits ⊤ G₀ s.P.face i)
      (broad : (s.P.patch I).Fits ⊤ s.G s.P.face j) (le : i.tempo ≤ j.tempo)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    ProxyLawAt D r c s G₀ K k mode b w i j C α := by
  have charge := (base.rank k up far broad C α).takes
  refine ⟨charge.pull (s.rankProxy G₀ mode i j), ?_⟩
  intro Q t p Y st v o punch x hx y hy
  obtain ⟨_,ha⟩ := Set.nonempty_Ioo.2 ((t.salon p Y).pantry.rate_pos D K)
  have tour := permit.rank s.ready.viable cov.ne (th.sub.trans s.ready.sub) U punch ha
  obtain ⟨_,hv,gap⟩ := tour.gap fit ((sector_sub th.sub).apt broad) le up hy hx
    (s.P.rankEntry mode G₀ s.G j) charge
  exact gap.trans ((rankLawAt s payor mesa civil th k up far broad C α).gap
    t p Y st punch hv hy)

lemma proxyCredential (z : Dolly s G₀) {j} (h : z.Authorizes j)
      (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    Credential D r s K z.foyer mode (z.salary h k mode C α) C α := by
  have f := credential (K := K) s payor mesa civil th (z.visit h) k up C α
  refine ⟨f.takes.pull (z.walk mode j), f.calm.pull (z.walk mode j), ?_⟩
  rintro Q t v o ⟨p,Y,st,clear⟩ x hx y hy
  have charge := (base.width (z.visit h) k up C α).takes

  obtain ⟨_,ha⟩ := Set.nonempty_Ioo.2 ((t.salon p Y).pantry.rate_pos D K)
  have tour := permit.width s.ready.viable cov.ne (th.sub.trans s.ready.sub) z.wide clear ha
  obtain ⟨_,hv,gap⟩ := tour.gap z.fit ((sector_sub th.sub).apt h.fit) h.le up hy hx
    ((z.visit h).entry G₀ mode) charge
  have eq : z.salary h k mode C α = _ :=
    (charge.pull_comp (z.walk mode j) ((z.visit h).entry G₀ mode)).symm
  rw [eq]
  exact gap.trans (f.bonus ⟨p,Y,st,clear⟩ hv hy)

lemma regimeAt (state : Union.Republic W D r) : RegimeAt D r c s G₀ K := by
  have op := operaAt s state base.armoire payor.port permit th cov
  exact {
    toOperaAt := op
    rank := rankLawAt s payor mesa civil th
    proxy := proxy s payor mesa civil th cov permit base
    width z k _ up C α :=
      (credential s payor mesa civil th z k up C α).poster (op.staged z) up
    widthProxy z _ h k _ up C α :=
      (proxyCredential s payor mesa civil th cov permit base z h k up C α).poster
        (op.skinny z) up
  }


omit payor mesa civil th cov permit [HaveLocale] [DayLaw]

lemma straight [BareLaw] : Straight c s := by
  have d := s.ready.viable.duty
  constructor
  · intro z k mode up C α
    have e : z.entry s.G mode = 𝟙 _ :=
      (bareLaw _ mode).base.enter_id (z.act.age d.toFits d.warm).grown
    rw [Visit.salaryAt, e]
    exact (base.width z k up C α).takes.pull_id
  · intro k mode up I J U V b w i far fit C α
    have e : (s.P.seat.years I).next U mode s.G i.data s.G i.data = 𝟙 _ :=
      (bareLaw _ mode).base.enter_id ((Pulp.rankDeck fit s.ready.cove.ne).age d.toAwake).grown
    rw [rankSalaryAt, e]
    exact (base.rank k up far fit C α).takes.pull_id

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
