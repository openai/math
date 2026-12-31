module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

/-!
# Green beacon
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Point

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]


namespace Atrium

variable (W : Atrium S) {I : Type}

abbrev advertise (p) (e : I → (W.B.prime p).Eval) : Beacon W.bg I where
  p := p
  C i := (W.o p (e i)).C
  cast i := (W.o p (e i)).cast
  tuner := W.f.tuner
  geo i := (W.o p (e i)).geo
  choir i := (W.o p (e i)).choir
  vocal i := (W.o p (e i)).vocal

inductive Green : (o : Beacon W.bg I) → S.Scope o.p → Prop
  | mk (p) (e : I → (W.B.prime p).Eval) (h : S.Strong p) (l : S.Scope p) :
    Green (W.advertise p e) l

variable {W} {o : Beacon W.bg I} {l : S.Scope o.p}

theorem Green.strong (g : W.Green o l) : S.Strong o.p := by
  cases g; assumption

theorem Green.good (g : W.Green o l) (i : I) : W.good (o.out i) l := by
  cases g with
  | mk p e h l => exact W.good_o p (e i) h l

theorem good.green {o : Outpost W.bg} {l : S.Scope o.p} (g : W.good o l) (I : Type) :
    W.Green (Beacon.const I o) l := by
  cases g.2 with
  | mk p e => exact Green.mk p (fun _ => e) g.1 l

end Atrium

end OAI.NumberTheory.Langlands.LatticeModifications
