module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SilhouetteRegime
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WalkPermit
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch

/-! # Staging quests -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}]
  {D : Daylight S} {r : Reservoir} {c : Census}
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  {G₀ : Face} {K : Set S.clock.Color}
  (state : Union.Republic W D r) (ward : Locker.Armoire s.g r)

include state ward

lemma staged {I} {z : Union.Foyer s.P I} (site : Arena s z)
    (cov : Cove s.g K s.P.t z.G s.j) : Staged D r s K z where
  toArena := site
  quest _ _ _ h := by
    obtain ⟨_,_,w⟩ := h.witnesses
    obtain ⟨_,bare⟩ := w.brace ward cov site
    exact state.quest bare

lemma operaAt [Reamp.{0}] [W.Installed]
    (port : Port W D r c)
    (permit : WalkPermit W D r)
    (th : s.P.Thin G₀ s.G) (cov : Cove s.g K s.P.t G₀ s.j) :
    OperaAt D r s G₀ K := by
  have may (z : Dolly s G₀) {j} (fit : (s.P.target Rush.Index).Fits ⊤ s.G s.P.face j)
      (le : z.i.tempo ≤ j.tempo) : z.Authorizes j :=
    ⟨fit,le,Pulp.fits_act s.ready.cove.ne z.wide fit⟩
  exact {
    armoire := ward
    fresh t p Y st :=
      Pantry.Gate.serve ⟨cov,st.valid⟩ (port s.P.toDonor).ignition.fuel
    staged z := staged s state ward
      ⟨z.wide,⟨cov.ne,z.act.under,fun _ p => th.sub.trans (z.act.covers _ p)⟩,
        z.act.ok,z.act.wide⟩ cov

    skinny z := staged s state ward ⟨z.wide,Pulp.fits_act cov.ne z.wide z.fit⟩ cov
    may z := may z
    later z := by
      have sub := th.sub.trans s.ready.sub
      obtain ⟨_,fit,eq⟩ :=
        (permit.width_tour s.ready.viable cov.ne sub z.wide).reach z.fit s.ready.sub
      exact ⟨_,may z fit eq.le,eq⟩
  }

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
