module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reads.Read
public import OAI.NumberTheory.Langlands.LatticeModifications.Table

/-!
# Reading through pulse translation to the Table
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open Filter Pair
open ArithmeticIntersections Arith Supply Solo Pair.Illum Exchange Exchange.Glacier

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}] [DG.Db.Law] [VelocityKit.{0}]
  {W : Palace S} {D : Daylight S} {r : Wall.Reservoir}
variable {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse}

theorem Station.Reads.forecast {C : Worth.Patch S} {c : Seal.Mode} {e : H.spool}
    {y : H.Y c e} {ψ : y.hall.cat → ℂ} {a : ℝ} {Ω L}
    (h : H.Reads D r p y ψ a Ω L) (yes : C.Allows Ω) :
    (H.sky c C D r p).Forecast y ψ a Ω L where
  area := fun _ le => (yes.mono le).area
  cts := h.1
  reads := by
    intro g hg V hv ε pos
    obtain ⟨x, q, clear, shifts, beat⟩ := h.2 g hg V hv ε pos
    exact ⟨x, _, ⟨q, clear, rfl⟩, shifts, beat⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
