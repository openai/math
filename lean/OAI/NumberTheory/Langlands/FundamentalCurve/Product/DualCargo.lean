module

public import OAI.NumberTheory.Langlands.PaletteGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Cargo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Freight
import OAI.NumberTheory.Langlands.Base.PalettesBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorTheory.ColorFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Local markings on the mixed labels

A convenience wrapper, producing the cargo to which `amplify_cargo` applies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product
open ArithmeticIntersections Boarding

theorem dualCargo {B : Base} {d : Mixed.DualSpindle B} (h : d.Good) (F : GField) :
    (B.pal F).Good ∧
    ∃ c : Cargo d.tape F, c.Good (d.label F) ∧ ∀ v, c.Clustered (d.label F) (B.pal F) v := by
  have := Arith.haveGroupingKit
  have := Arith.HaveCanSpec.proved
  have := Arith.HaveTiltTrick.proved
  have := Mixed.ColorTheory.proved
  have := h.emitter
  have := h.primal
  have g := B.palGood.good (Set.mem_univ F)
  exact ⟨g, _, freight (r := d.r) (h.spindle.closes d.E.palGood) B.P d.E.palGood
    (Set.mem_univ F) g (fun v => h.dual.place F (.finite v))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Product
