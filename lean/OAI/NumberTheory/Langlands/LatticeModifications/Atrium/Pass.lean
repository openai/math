module

public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.VoucherAPI.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner

/-! Tickets for every sample. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Atrium

open CategoryTheory.Langlands

variable [VelocityKit.{0}]
variable (W : Atrium S) [W.B.Valid] [W.Physical] [Festival.VoucherAPI]

omit [W.Physical] in
theorem runs_sample (pass : W.f.Headliner) (p) [(W.B.prime p).Central]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
      [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (s : SkySample (W.B.prime p) C) :
    (W.f.lift.vocal s).Runs (W.chorus p s.e) := by
  obtain ⟨_, _, _, _, _, _, ar, _, hm, sound, joint, hj⟩ := pass.tickets
  have := pass.lift
  exact (Festival.VoucherAPI.issue W.f s (pass.screen.reg (Set.mem_univ _))
    ar hm sound joint hj).2.2.1

theorem runs (pass : W.f.Headliner) (p e) : (W.o p e).vocal.Runs (W.chorus p e) := by
  suffices ∀ e' (V : TFun W.B.R.N (FB (W.o p e).C)) v,
      W.Landed p e' V v → v.Runs (W.chorus p e') from
    this e (W.o p e).cast (W.vocal p e) (Physical.landed p e)
  let := W.center p
  rintro _ _ _ ⟨s, _⟩
  exact W.runs_sample pass p s

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
