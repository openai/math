module

public import OAI.NumberTheory.Langlands.Landing
public import OAI.NumberTheory.Langlands.Reamp

/-!
# The wider amplification in the actual low construction

On the very wires, through the very store. All cuts actually obtained
from passive cuts; batteries with a cofinality guarantee. `IsPull`
certifies agreement, including on the nose for closing the prescribed
pack (after the required rebracketing isomorphism).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  [Wires.ExtensionKit.{0,0}]

namespace Dock

variable {B : Cloud} [B.Central] {F : TFun B.N (FB C)}

structure Burst (L : Dock B F) where
  D : ChartBook B.S
  K : PackOn D B.N
  cofinal : K.Cofinal B.W.rank
  amp {d} (hd : 0 < d) :
    (port F hd).sys.Amplifier K (B.R.port hd).sys
  full {d} (hd : 0 < d) : (amp hd).Full
  dances {d} (hd : 0 < d) :
    (amp hd).Dances (.id B.S) (B.R.controller d).storage
  base {d} (hd : 0 < d) {X} (U : Sb (win d (F X))) :
    (amp hd).base U = L.cut hd U
  down_push {c d X} (hc : 0 < c) (le : c ≤ d) (i)
      (U : Sb (win d (F (K.bat i ⊗ₒ X)))) :
    (amp hc).close i ((down _ le).push U) =
      (B.W.down le X).push ((amp (hc.trans_le le)).close i U)
  down_pull {c d X} (hc : 0 < c) (le : c ≤ d) (i)
      (U : Sb (win c (F (K.bat i ⊗ₒ X)))) :
    (amp (hc.trans_le le)).close i ((down _ le).pull U) =
      (B.W.down le X).pull ((amp hc).close i U)
  decoder (i) (X : B.N) : ∃ a : B.W.Mat (K.bat i ⊗ₒ X) X,
    a.IsIso ∧ ∀ (d) (hd : 0 < d) (U : Sb (win d (F (K.bat i ⊗ₒ X)))),
      (amp hd).close i U = (B.W.coeff a d).push (L.cut hd U)

variable {N : Ac.{0}} [Tensor N] {S : Store.{0}} {D : ChartBook S}
  {P : PackOn D N} {G : TFun N B.N} {L : Dock B F}

/-- Existence of wider amplification under a label. -/
def Label.Exhibits (l : L.Label G P) : Prop :=
  ∃ (v : L.Burst) (π : D.Morphism v.D l.ρ) (t : P.Transport v.K π G),
    ∀ (d) (hd : 0 < d), (v.amp hd).IsPull t (l.amp hd)

end Dock
end OAI.NumberTheory.Langlands.Low
