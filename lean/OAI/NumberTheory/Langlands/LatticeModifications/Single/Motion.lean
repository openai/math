module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Petal
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Admission
public import OAI.NumberTheory.Langlands.ChargePull

/-!
# Face entry comparison of the binary pairing

With the kernel sale activated at the full pair of faces and their
petals, compare the value ("color") computed on narrowed vs wide
chambers, assuming

* entry passports (admission and categorical isomorphism),
* compatibility of charges (narrow ones are pullbacks from wide
  by those very entry functors), and
* access to illuminated readings at the endpoints (`Deal.Lit`).

Keeps the year frame, stock, common supplies, spool etc. Uses the
associated sale *also* on the narrow faces, the kernel recipe
unchanged. No price-specificity requirement on Lit (in particular
no matching-width hypothesis on the wide endpoint booth).

Axes left then right — x then y in notation here, Y then X in
Plaza/Era.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open Supply DG Pair Pair.Illum _root_.CategoryTheory

set_option autoImplicit false

namespace Stall
variable {I : Type} [Serre.Available.{0}]
  {f : Starlight} {U : UFrame I} {Z : Type} (S : Stall f U Z)

abbrev enter (F G : Face) := (f.years I).next U S.c F S.m G S.m

structure Passport (F G : Face) : Prop where
  admits : ((f.years I).stage U).Admits S.c F G S.m
  iso : IsIso (S.enter F G)
end Stall

class MotionAPI : Prop where
  color {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {S : Stall f U Z} (c : S.PetalCache)
    {F G} (l : Petal S.σ.left F) (r : Petal S.σ.right G)
    (px : S.Passport F S.t.fx) (py : S.Passport G S.t.fy)
    {e : Spool f U} (x : S.left S.t.fx e) (y : S.right S.t.fy e)
    (x' : S.left F e) (y' : S.right G e)
    {χ ψ} (hx : Deal.Lit S.bank x.hall χ) (hy : Deal.Lit S.bank y.hall ψ)
    (hx' : Deal.Lit S.bank x'.hall ((S.enter F S.t.fx).pull χ))
    (hy' : Deal.Lit S.bank y'.hall ((S.enter G S.t.fy).pull ψ)) (z : Z) :
    (S.deal x y).color S.bank z χ ψ =
    (S.deal x' y').color S.bank z ((S.enter F S.t.fx).pull χ) ((S.enter G S.t.fy).pull ψ)

end OAI.NumberTheory.Langlands.LatticeModifications.Single
