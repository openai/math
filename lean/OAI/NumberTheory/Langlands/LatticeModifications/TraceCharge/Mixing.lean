module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Activation
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Anchored
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse.Clamp
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-! # Deploying mixed decks -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission XP Oriel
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
  [HaveLocale] [DayLaw] [Solo.Desk W] [Dust.ChartKit] [GapWalk.Law]
  (payor : Payor W D r c) (mesa : MesaSlim W D r c)
  (civil : ∀ k : Caliber s.g c, Civil k.d.A (s.P.gauge (beta s.g) s.G))
  {G₀ : Face} {K : Set S.clock.Color}
  (th : s.P.Thin G₀ s.G)
  (cov : Cove s.g K s.P.t G₀ s.j)
  (permit : WalkPermit W D r)
  (base : Regime D r c s)

include payor mesa civil th cov permit base

lemma mixing (state : Union.Republic W D r) (z : Mixer s G₀) : Mixed D r c s K z := by
  have stage := staged s state base.armoire z.arena cov
  refine ⟨stage,?_,?_⟩
  · let x : Concourse W := ⟨s.P,s.G,fun {G} t => by
      have : G.slots.Nonempty := t.slots.symm ▸ (by simpa [Face.slots] using s.ready.cove.ne)
      simpa [Face.slots] using this, s.ready.sub,.full,z.H,z.wide⟩
    let A : x.Spot G₀ := ⟨z.deck,z.m,th,z.act⟩
    obtain ⟨i,h⟩ := A.has_last
    refine ⟨i,h.fit,h.mem,fun b m => ?_,h.agree⟩
    rw [h.tempo]
    exact (A.act.under.valid.le_last m).1
  intro a j h k mode up C α
  refine anchored s payor.port z stage a ?_ h k up C α
    (proxyCredential s payor mesa civil th cov permit base a.pad h k up C α)
  have v := s.ready.viable
  have dawn := v.toFits.dawn v.duty.warm z.act.wide
  have src := Pulp.fits_act z.act.ne z.wide a.fit
  have sub := Finset.singleton_subset_iff.mpr a.mem
  exact src.ok.augments z.act.ok z.act.under.valid le_rfl rfl sub a.agree one_pos
    (.of_factors (dawn.flux src.under z.act.under sub))

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
