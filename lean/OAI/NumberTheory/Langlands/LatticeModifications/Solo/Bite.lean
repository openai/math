module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Leap
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Mesa.Spec
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Relay.Meal

/-!
# Leap into lunch

Transport this particular gap from rank to the relay point, then use
reception there. It matters that our meal has two sources of truth:
bounty earns through the remainder (so we can grant for subplaques), and
pulling it back across the leap still gives the direct rank income.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open XP Oriel Wall

private lemma size {R : Roster} {S : Wall.Shape R} (j : S.Flare) (r : ℝ) (y : ℚ) (z : ℂ) :
    r • (ribbon j 1 y * z) = ribbon j r y * z := by
  have e : ribbon j r y = r * ribbon j 1 y := by unfold ribbon; ring
  rw [e, Complex.real_smul, Complex.ofReal_mul, mul_assoc]

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel
open AG AG.Space
set_option autoImplicit false


private theorem supper [Leap] [ReceptionAPI] [BareLaw]
    [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {R : Roster} {S : Wall.Shape R} {j : S.Flare}
    {A : Ordnance S} {F : Face} {d : Wall.Dial S F}
    {k : j.Seal A.D} {ν : A.D.Trace} {N : Set A.D.Stone}
    [ChowBM R.k] [Biv (AG.Space R.k)] [Good (pt R.k)]
    [Orientation R.k]
    [MarkActionLaws R.p R.k R.n R.E]
    [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
    [WTProgram R]
    {I J : Type} {T : Theme I} {T' : Theme J}
    {x : Years K T} {x' : Years K T'} {U : UFrame I} {V : UFrame J}
    {β : U.Branch V} {f : Shift x β x'} {c : Seal.Mode}
    {a m n t u b b' s r v}
    {p : (A.alcove d).Bounty (x.venue U c F m)}
    {q : (A.alcove d).Bounty (x'.venue V c F n)}
    (shine : Shine f b b' s F a t u m n r) (toll : r = v)
    (serves : ∃ adm, Reception j k ν 1 N a b' s adm q ∧ adm N u)
    (carries : p.Carries q ((bareDepot K c).emit f F m n) r) {τ} (paid : p.Pays τ)
    (amb : j.Amber) (res : Oriel.Resonant j d) (bal : A.D.Balanced ν)
    {e} (he : e ≤ j.base.profile.dim)
    (state : WTProgram.State A d j.base.i j.m e)
    {w : (x.scene U F m).seed.Obj} (ord : Ordinary w)
    {y : ℚ} (hy : 0 ≤ y)
    (α : MarkCH A.D.wtRep j.base.profile.word) :
    Oriel.gap x U b s c F m w (brow t m y) (p.income j.base.i j.m e α) =
      ribbon j v⁻¹ y * ν.mean bal N
        (MarkCH.echo A.D.wtRep
          (MarkCH.act A.D.wtRep (Corr.transpose (j.made (j.base.profile.dim - e))) α)) := by
  have left : (x.venue U c F m).Staffed :=
    ⟨inferInstanceAs (Finite ↥F), _, (bareLaw _ c).base.bench shine.src⟩
  have right : (x'.venue V c F n).Staffed :=
    ⟨inferInstanceAs (Finite ↥F), _, (bareLaw _ c).base.bench shine.tgt⟩
  obtain ⟨_, table, here⟩ := serves
  obtain ⟨_, hp⟩ := table.pays
  obtain ⟨_, ord', read⟩ := Leap.across shine table.mode ord hy (hp.income_isCharge state α right)
  rw [← toll, ← carries.income state α left right paid hp, read,
    ReceptionAPI.trace amb res table bal he state here ord' hy α]
  exact size ..

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}
  [W.Installed] [Payroll W] [W.Equipped] [Desk W] [Gusts W]
  [Theme.GrowLaw] [CableKit] [BareLaw] [TailLaw] [Dust.ChartKit] [RankQuotients.{0}]
  [BookLaw] [Price.InitialAPI] [SealLaw]
  [Leap] [ReceptionAPI]
  {D : Daylight S} {r : Reservoir} {c : Census}

open Pulp

theorem Payor.mesa (pay : Payor W D r c) : Mesa W D r c := by
  constructor
  intro P g z d k G j a mode s σ K f E panel
    I J U V q w far i fit o punch al ha up
    _ _ _ _ _ _ _ _ _ amb res bal e he state u ord y hy α
  have duty := E.viable.duty
  let m := Classical.choice (duty.relay mode E.ne far fit)
  have serves := m.meal pay.toWidthPayor E far panel punch al ha up
  have shine : Shine (P.step P.pol q w) (P.seat.dials I)
      ((P.plate P.pol).buttons (hours w)) P.degree G a (P.seat.lights o I)
      (P.lights P.pol (o.visit P.turn) (hours w)) i.data m.n (P.toll G) :=
    ⟨m.air, pay.port.rankBacking E.viable ha (rankDeck fit E.ne) punch,
      pay.port.backing E.viable ha m.actual punch,
      (duty.radiate (far.post (stageStep V)) G o i.data _).1⟩
  exact supper shine E.toll serves (m.carries_wage pay.toWidthPayor E far fit)
    (pay.pays E far fit mode) amb res bal he state ord hy α

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
