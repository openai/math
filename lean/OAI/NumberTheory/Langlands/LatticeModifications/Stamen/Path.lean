module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Hearth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult

/-! # Multiplication with target the joint packet -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Bench
open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I} {q : Lamps M} (h : Hearth U q)
    {x y : Batch M.N} (hx : Fits U q x) (hy : Fits U q y)
    (hz : Fits U q (x.mul y)) [Serre.Available.{0}]

def fuse : Mor (h.setting.see (wick h hx ⊗ₒ wick h hy)) (dish U q (x.mul y)) :=
  (plan U q).map _ (h.setting.see (wick h hz))
      (fun i => (q i).eval.map (M.mult i _ _)) ≫ₐ (peek h hz).inv

/-- Gate projection to the joint packet. -/
def path (w : h.setting.Watts) :
    Mor (w.stage (h.setting.see (wick h hx)) (wick h hy)) (dish U q (x.mul y)) :=
  (w.zip _ _).hom ≫ₐ fuse h hx hy hz

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
