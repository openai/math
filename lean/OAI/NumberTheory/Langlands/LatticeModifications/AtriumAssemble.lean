module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Airport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.FabricAPI.FabricAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.VoucherAPI.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Agency
public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Vestibule.Make
import OAI.NumberTheory.Langlands.LatticeModifications.LibraryValid
import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.SocketLand
import OAI.NumberTheory.Langlands.Low.Dock.Label.KnobFirm
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Open
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Sweep

/-! # Assembling the installation -/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith Rates
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun]

section Equipment
variable [RichAPI] [NeutralEchoAPI]

theorem Vestibule.addWarehouse [LimitsAPI] [DiagonalAPI] [Transverse.FlagAPI]
    [Slots.Kit.{0, 0}] [Foundry.FabricAPI] (W : Vestibule S) [W.B.Valid] :
    Transverse.Strong (len W.B.R.N) ∧
    Spigot.Supply (fun X : W.B.R.N.op => len W.B.R.N X.unop) ∧
    ∃ V : Warehouse S, V.toVestibule = W ∧ V.Equipped := by
  have := retBase W.B
  have := richBase W.B
  have := NeutralEchoAPI.of_ret W.B.R
  have sizes := AllLengths.exists_len (C := W.B.R.N)
  refine ⟨(Transverse.FlagAPI.both W.B.R sizes).1.strong,
    (W.B.R.spigot_supply sizes).2, W.equip sizes ?_⟩
  intro w
  exact ⟨W.bg.rep.valid _ _, fun h _ => W.bg.rep.lib_mul_isIso _ h⟩

end Equipment

variable [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Warehouse
variable (W : Warehouse S)

theorem stockpile [AirportAPI] [W.B.Valid] [W.Equipped]
    (supply : Spigot.Supply (fun X : W.B.R.N.op => len W.B.R.N X.unop))
    (p : Nat.Primes) (e : (W.B.prime p).Eval) :
    Nonempty (W.Socket p e) := by
  let := W.center p
  obtain ⟨a⟩ := AirportAPI.airport W.B p e
  obtain ⟨L, h⟩ := a.land W.M0 (TFun.id W.B.R.N) W.small0
  refine W.socket p e L ?_ supply a.s a.actual a.site h a.attained
  intro label D fit
  exact label.knob_firm fit

end Warehouse

variable [VelocityKit.{0}]

variable [LimitsAPI] [DiagonalAPI] [Transverse.FlagAPI]
  [Slots.Kit.{0, 0}] [Foundry.FabricAPI] [RichAPI] [NeutralEchoAPI]
  [AirportAPI] [Festival.VoucherAPI] [EvalRank] [AgencyAPI] [Rates.StageAPI.{0}]

public theorem Vestibule.opening
    (W : Vestibule S) [W.B.Valid] (h : W.f.Headliner) :
    ∃ V : Palace S, V.toVestibule = W ∧ V.Excellent := by
  obtain ⟨strong, supply, U, rfl, equipped⟩ := W.addWarehouse
  obtain ⟨V, rfl, physical, installed, stocked, practiced, home⟩ :=
    U.deploy (fun p => letI := U.center p; h.ready p) (U.stockpile supply)
  have opening := V.begin h
  have lift := opening.lift
  exact ⟨V, rfl, inferInstance, ⟨opening, equipped, installed, stocked⟩,
    practiced, V.clean_of_opening, V.fund_mass, strong, h, home⟩

end OAI.NumberTheory.Langlands.LatticeModifications
