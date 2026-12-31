module

public import OAI.NumberTheory.Langlands.Low.Dock
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp

/-!
# Labeling slots in a low window actor

Support, move and amplification compatibility for closing slots.
The source wires (and passive ambient) and battery pack need not exhaust
the actual low construction; they can instead map in by a tensor functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Dock

open CategoryTheory.Langlands

open scoped Ac

variable {C N : Ac.{0}} [Tensor N] [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  [Wires.ExtensionKit.{0,0}]
  {B : Cloud} [B.Central] {F : TFun B.N (FB C)}
  {S : Store.{0}} {J : ChartBook S}

/-- Slots (with pack K) that can be closed at a dock on a given set of wires. -/
structure Label (L : Dock B F) (G : TFun N B.N) (K : PackOn J N) where
  ρ : S.Hom B.S
  amp {d} (hd : 0 < d) :
    ((port F hd).pull G).sys.Amplifier K ((B.R.port hd).pull G).sys
  dances {d} (hd : 0 < d) :
    (amp hd).Dances ρ (fun X => (B.R.controller d).storage (G X))
  base {d} (hd : 0 < d) {X} (U : Sb (win d (F (G X)))) :
    (amp hd).base U = L.cut hd U
  down_push {c d X} (hc : 0 < c) (le : c ≤ d) (i)
      (U : Sb (win d (F (G (K.bat i ⊗ₒ X))))) :
    (amp hc).close i ((down _ le).push U) =
      (B.W.down le (G X)).push ((amp (hc.trans_le le)).close i U)
  down_pull {c d X} (hc : 0 < c) (le : c ≤ d) (i)
      (U : Sb (win c (F (G (K.bat i ⊗ₒ X))))) :
    (amp (hc.trans_le le)).close i ((down _ le).pull U) =
      (B.W.down le (G X)).pull ((amp hc).close i U)

  decoder (i) (X : N) : ∃ a : B.W.Mat (G (K.bat i ⊗ₒ X)) (G X),
    a.IsIso ∧ ∀ (d) (hd : 0 < d) (U : Sb (win d (F (G (K.bat i ⊗ₒ X))))),
      (amp hd).close i U = (B.W.coeff a d).push (L.cut hd U)

namespace Label

variable {L : Dock B F} {G : TFun N B.N} {K : PackOn J N} (l : L.Label G K)
variable {d : ℝ} (hd : 0 < d) {X : N}

def hide (i) (U : Sb (win d (F (G (K.bat i ⊗ₒ X))))) : Sb (B.W.eval d (G X)) :=
  (l.amp hd).close i U

theorem len_hide (i) (U : Sb (win d (F (G (K.bat i ⊗ₒ X))))) :
    (len B.C).sb (l.hide hd i U) = (len C).sb U :=
  div_left_inj' hd.ne' |>.mp ((l.amp hd).rk_close i U)

theorem support (i) (U : Sb (win d (F (G (K.bat i ⊗ₒ X))))) :
    (B.R.controller d).Supports (l.ρ.region (J.loc i)) (l.hide hd i U) :=
  (l.dances hd).support i U

theorem move_hide {m i j} (hm : J.Sends m i j)
    (U : Sb (win d (F (G (K.bat i ⊗ₒ X))))) :
    B.R.moveSb (l.ρ.move m) (l.hide hd i U) =
      l.hide hd j (((eval F d).map (G.map ((K.ren hm).hom ▷ₐ X))).push U) :=
  (l.dances hd).equiv hm U

end Label
end OAI.NumberTheory.Langlands.Low.Dock
