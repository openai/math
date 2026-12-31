module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Device
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based

/-!
# Device movements and split inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve ED Scope

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {R : Arith}
  {k : Type} [Field k] {k₀ : Scalars C k}
  {B : Type} [CommRing B] [Algebra k B]
  {X : C} (P : S.Paint R)
  {S' : Scope C} {R' : Arith} (P' : S'.Paint R')
  (j : S.Shift S') (m : BasedTMap P.F P'.F)

/-- Compatibility of based functor with shift. -/
def Carries : Prop :=
  ∀ {X} (p : S.Cut X), m.cut (P.chip p) = P'.chip (j.cut p)

namespace Key

variable (q : Key k₀ B S X)

def Passive : Prop :=
  ∀ b, (P.bundle X).Integral (P.bundle X) (q.action P b)

end Key

variable
  [Division] [Algebra K0 k]
  {d d' : Type} [Fintype d] [Fintype d'] {Y : C}
  {B' L : Type} [CommRing B'] [Algebra k B'] [CommRing L] [Algebra k L]

/-- Split input: on pairs of arrows, the scope action of the mixed frame
is the tensor of actions of the component frames. -/
def Blend (r : Key k₀ L S (X ⊗ₒ Y)) (m : Framed k (d ⊕ d') L)
    (q : Key k₀ B S X) (p : Framed k d B)
    (q' : Key k₀ B' S Y) (p' : Framed k d' B') : Prop :=
  ∀ {W W' V V'} (a : Division.Arrow W W') (b : Division.Arrow V V'),
    r.op (m.eval (Division.box a b)) = q.op (p.eval a) ⊗ₐ q'.op (p'.eval b)

variable {P P' j m}

namespace Device

variable (m) (a : Device P X d)

def move : Device P' X d where
  A := a.A.post m.bundleAF
  g := ⟨fun W => (m.g.iso (a.g.e W)).trans (m.giso X)⟩

end Device

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
