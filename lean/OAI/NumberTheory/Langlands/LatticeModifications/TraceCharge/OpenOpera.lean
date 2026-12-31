module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.WideLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch

/-! # Building the joint quest -/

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

lemma opera (port : Port W D r c) (state : Union.Republic W D r)
    (ward : Locker.Armoire s.g r) : Opera D r s where
  armoire := ward
  fresh t p Y st :=
    Pantry.Gate.serve ⟨s.ready.cove,st.valid⟩ (port s.P.toDonor).ignition.fuel
  quest := by
    intro ι _ Q t v o h z
    obtain ⟨k,Z,valid,_⟩ := ward.plain Q
    choose p Y clear using (fun i => h.paid i)
    apply state.quest (bare := Locker.box k Z)
      (M := fun i => ((t i).salon (p i) (Y i)).pantry)
    exact ⟨s.ready.viable,z.wide,z.act,⟨s.ready.cove,valid⟩,fun i => (clear i).2,h.disjoint,
      fun i x _ => (t i).toll (p i) (Y i) k Z (v := v i) (w := v i) Set.Subset.rfl x⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

