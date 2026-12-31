module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Invitation
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance

/-! # Width gap calculation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x}
  {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}

/-- Difference of width Euler polynomials. -/
def duelist (w : (x.scene U F m).seed.Obj)
    {c : Seal.Mode} (B : (x.venue U c F m).C.Obj) : MvPolynomial F ℂ :=
  (x.venue U c F m).P.χ B - (x.venue U c F m).P.χ (((x.scene U F m).gen c).obj w)

class AnnualAPI : Prop where
  eval [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {t : Narrow x}
      {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
      {b : x.Buttons} {s : ℕ → ℕ}
      {c z : Seal.Mode}
      {w : (x.scene U F m).seed.Obj} {y : ℚ}
      {B : (x.venue U c F m).C.Obj}
      {f : B ⟶ ((x.scene U F m).gen c).obj w}
      (hb : t.Backed U F a m b s)
      {n : ℕ} {fare : Qty → ℚ → ℝ}
      (ht : XP.Brilliance t U F a m n fare)
      (hw : Ordinary w) (hf : Wh t U F a m c z w y f)
      (q : F → ℚ)
      (live : Live F a (w.1.val.width + F.extend q) y) :
    MvPolynomial.eval (rc (qr q)) (duelist w B) = -(fare (w.1.val.width + F.extend q) y : ℂ)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
