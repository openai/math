module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeStage

/-!
# Stock survives a change of caches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

variable (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  {Q : (s.g.shape s.g.base).Center} {r : Reservoir}

/-- Choose tokens one row at a time. Whatever caches a later issuance
(e.g., Billet) supplies will work for `Stock`, if they give salon stock. -/
theorem Siting.stockOption (arm : Locker.Armoire s.g r)
    (o : Locker.Request Q) (ok : o.Valid) :
    ∃ b : o.Package, (∃ Y, (o.salon b Y).Stock r) ∧
      ∀ Y, (o.salon b Y).Stock r → Stock r s o b Y := by
  obtain ⟨b, X, p, fest⟩ := arm.salon o ok
  refine ⟨b, ⟨X, p⟩, fun Y stk => ⟨ok, stk, ?_⟩⟩
  have eq : (o.salon b Y).flare = (o.salon b X).flare := by cases o <;> rfl
  exact eq ▸ fest

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
