module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Mixed
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Credential
public import OAI.NumberTheory.Langlands.LatticeModifications.GapWalk.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WalkPermit

/-! # Anchor transport -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission _root_.CategoryTheory XP Oriel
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
  [DayLaw] [Solo.Desk W] [Dust.ChartKit] [GapWalk.Law]
  {G₀ : Face} {K : Set S.clock.Color}
  (port : Port W D r c)
include port

lemma anchored (z : Mixer s G₀) (stage : Staged D r s K z.foyer)
    (a : z.Anchor)
    (aug : Theme.Records.Augment Rush.frame G₀ a.i.data G₀ z.m 1)
    {j} (h : a.pad.Authorizes j)
    (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C)
    (f : Credential D r s K a.pad.foyer mode (a.pad.salary h k mode C α) C α) :
    Anchored D r c s K z a h k mode C α := by
  have src := Pulp.fits_act z.act.ne z.wide a.fit
  have v := s.ready.viable
  have age := src.age v.toFits v.duty.warm
  have age' := z.act.age v.toFits v.duty.warm
  have sub := Finset.singleton_subset_iff.mpr a.mem
  have iso : IsIso (a.incl mode) := age.incl_iso mode age' aug sub
    ⟨_,Finset.mem_singleton_self _,a.latest⟩
  refine ⟨iso, ⟨_,f.takes.pull (inv (a.incl mode)),f.takes.pull_inv _⟩,?_⟩
  intro salary takes eq
  refine Credential.poster ⟨takes, ?_, ?_⟩ stage up
  · rw [← takes.inv_pull (a.incl mode)]
    change (a.incl mode).pull salary = _ at eq
    rw [eq]
    exact f.calm.pull _

  rintro Q t u o ⟨p,Y,st,clear⟩ x hx y hy
  obtain ⟨b,hb⟩ := Set.nonempty_Ioo.2 ((t.salon p Y).pantry.rate_pos D K)
  have ass : s.P.Assured s.P.pol G₀ o b := fun act => port.backing v hb act clear
  have oath := ass.oath v.duty z.act.ne z.act.wide ⊤
  have sun := (v.toFits.dawn v.duty.warm z.act.wide).sunrise ⊤
  obtain ⟨_,e,ord⟩ := ordinary_seed (ass src) (G₀.pack x.1.val.width)
  have e := e.trans x.1.property.width.supports.extend_pack
  have incl := (GapWalk.Law.rule ⟨sun,z.act.ne,z.act.sub⟩ oath up).incl
    ⟨⟨src.under,src.under.valid.tempo⟩,src.covers,src.ok,age⟩
    ⟨⟨z.act.under,z.act.under.valid.tempo⟩,z.act.covers,z.act.ok,age'⟩ sub a.agree
    ⟨age.grown,age'.grown,aug⟩ ord hx e hy takes
  refine incl.symm.trans ?_
  have k := f.bonus (t := t) (v := u) (o := o) ⟨p,Y,st,clear⟩ ord hy
  rwa [← eq] at k

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
