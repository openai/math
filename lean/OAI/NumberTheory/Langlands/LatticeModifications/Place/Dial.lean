module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Tailor
public import OAI.NumberTheory.Langlands.Cloud.CloudTurnAmp
public import OAI.NumberTheory.Langlands.Low.Door.Knob
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Shine

/-!
# Knob-shine for a year
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

attribute [local instance] Podium.minusQ

variable {L : Store.{0}} {J : ChartBook L}

abbrev Podium.Knob (d : Podium B) (M : PackOn J B.N) := d.R.door.Knob d.emb M

variable {M : PackOn J B.N}
namespace Issuer
open WireSys
variable (t : Issuer d) (k : d.Knob M) (v : Size)

/-- Amplify under a view, defeq through `Cloud.turnAmp`. -/
def shine : Couture.Shine M.op (t.tailor.special v) where
  sys := ((d.R.door.sub v.property).sys.pull d.emb).op
  step := (t.pass v.property).op
  amp := d.A.turnAmp v d.emb (k.amp v.property)
  ρ := k.ρ
  dance := d.A.turnAmp_dances v d.emb _ _ (k.dances v.property)
  path {X} p := by
    let y := (t.pass v.property).sp (X := X.unop) p
    exact congrArg (fun z => d.A.turnCut v (Y := d.emb X.unop) z)
      (congrArg (fun g => Emb.toHom g |>.app y) (k.base v.property))

/-- Amplification challenge (positive, before turn) for a year. -/
abbrev boost (i : J.Chart) {X : B.N} (p : t.sys.pred (M.bat i ⊗ₒ X)) :
    Sb (d.A.W.eval v (d.emb X)) :=
  (k.amp v.property).close i ((t.pass v.property).sp p)


theorem shine_close (i : J.Chart) {X : B.N} (p : t.sys.pred (M.bat i ⊗ₒ X)) :
    (t.shine k v).amp.close i (X := X.op)
      ((t.shine k v).step.sp (t.sys.toOp _ p)) =
      d.A.turnCut v (Y := d.emb X) (t.boost k v i p) :=
  d.A.turnAmp_close v d.emb (k.amp v.property) i ((t.pass v.property).sp p)

omit [QLinear B.N] in
theorem boost_decoder {i : J.Chart} {X : B.N} {a} (h : k.Decoder i X a)
    (p : t.sys.pred (M.bat i ⊗ₒ X)) :
    t.boost k v i p = (d.A.W.coeff a v).push ((t.issue v.property).sp p) :=
  h.decode v.property ((t.pass v.property).sp p)

end Issuer
end OAI.NumberTheory.Langlands.LatticeModifications.Place
