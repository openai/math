module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical

/-!
# Income on any green beacon
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Point

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
variable {W : Atrium S} {I : Type}

theorem Atrium.Ecology.income_variable [W.Physical] {c : Census}
    (h : W.Ecology c) {o : Beacon W.bg I} {l : S.Scope o.p}
    (g : W.Green o l) : o.Income l := by
  cases g with
  | mk p e hp l =>
    intro y U f T t A z clim fits on ne
    obtain ⟨v,eff,pa⟩ := (h.winter p hp l).lunch (D := (W.advertise p e).vox)
      clim fits.inSeason on (fun i => (W.member p (e i)).has) ne
    exact ⟨v,eff,pa⟩

end OAI.NumberTheory.Langlands.LatticeModifications
