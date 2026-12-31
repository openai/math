module

public import OAI.NumberTheory.Langlands.Low.Door.Spec
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.WireSys.Pull

/-!
# Activation on recognized windows

A knob supplies the same battery chart amplifier at each width in
the recognition of a door. A firm knob has a literal decoder:
an active through arrow implementing that battery's chart closure
on every recognized passive cut, through every width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {B : Cloud} [B.Central] {F : TFun B.N (FB C)}
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {J : ChartBook S}

structure Knob (L : Door B F) (G : TFun K B.N) (P : PackOn J K) where
  ρ : S.Hom B.S
  amp {d} (hd : 0 < d) :
    ((L.sub hd).sys.pull G).Amplifier P ((B.R.port hd).sys.pull G)
  dances {d} (hd : 0 < d) :
    (amp hd).Dances ρ (fun X => (B.R.controller d).storage (G X))
  base {d} (hd : 0 < d) :
    (amp hd).base = (L.openEmb hd).pull G

namespace Knob

variable {L : Door B F} {G : TFun K B.N} {P : PackOn J K}
variable (k : L.Knob G P)

structure Decoder (i : J.Chart) (X : K) (a : B.W.Mat (G (P.bat i ⊗ₒ X)) (G X)) : Prop where
  inv : ∃ b, a ≫ₐ b = aid _ ∧ b ≫ₐ a = aid _
  decode {d} (hd : 0 < d) (p : (L.sub hd).sys.pred (G (P.bat i ⊗ₒ X))) :
    (k.amp hd).close i (X := X) p =
      (B.W.coeff a d).push (L.cut hd p.val)

def Firm : Prop := ∀ i X, ∃ a, k.Decoder i X a

end Knob

end OAI.NumberTheory.Langlands.Low.Door
