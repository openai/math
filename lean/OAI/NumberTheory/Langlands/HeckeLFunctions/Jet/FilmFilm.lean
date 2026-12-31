module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.TollSize
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Tint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Run
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Plates.Hessian
public import OAI.NumberTheory.Langlands.ED.ProductDefs

/-!
# Input/output criterion for jet test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory.Langlands

open scoped Ac
open ED ArithmeticIntersections Arith Scope
variable [Division]
  {C : Ac.{0}} [Tensor C] {U S : Scope C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
  {d : ℕ} {X Y : C}

abbrev StampDiag (d : ℕ) (R : Arith) := Diagram (Stamp d) R.B

structure Bright (s : Scalar R) (A : StampDiag d R) (D : Set (Width (Stamp d))) : Prop where
  horiz : s.Horizontal A
  rank : brank (A 0) = 1
  upper : Upper D
  zero : 0 ∈ D
  cap (W) : W ∈ D → R.capacity 0 (R.obj (A W)) = bdeg (A W)

/-- A site of projection from unary wires to the product. -/
structure Port (P : U.Paint R) (P₁ : S.Paint R₁) where
  j : U.Shift S
  m : BasedTMap P.F P₁.F
  carries : Carries P P₁ j m

/-! Error of two films. -/

def exposure (A : StampDiag d R) (n) := bdeg (A (tollSize d n))

def flare (A : StampDiag d R) (m : ℝ) (n) :=
  R.capacity (-m) (R.obj (A (tollSize d n)))

def blur (A A' : StampDiag d R) (m : ℝ) (n : ℕ) :=
  flare A m n * exposure A' n + exposure A n * flare A' m n

abbrev Iris (R : Arith) := ∀ {d}, StampDiag d R → Plates d

def Key.Live {B : Type} [CommRing B] [Algebra k B] (q : Key k₀ B U X) (P : U.Paint R) : Prop :=
  ∀ b, (P.bundle X).Rat (P.bundle X) (q.action P b)

/-- Weight-polynomial for any pair of bright tapes in unary, and test
via any mixed devices restricting to the given unary devices. -/
def Quality (k₀ : Scalars C k) (π : Iris R)
    (x : Port P P₁) (y : Port P P₂) : Prop :=
  ∀ {d} {A A' : StampDiag d R} {D D'}, Bright (ink P k₀) A D → Bright (ink P k₀) A' D' →
    ∃ f, Crossings f ((π A).beta (π A')) ∧
      ∀ {B B' V : Type} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
        [CommRing V] [Algebra k V]
        {X Y : C} {q : Key k₀ B U X} {q' : Key k₀ B' U Y}
        {p : Framed k (Stamp d) B} {p' : Framed k (Stamp d) B'}
        {r : Key k₀ V S (X ⊗ₒ Y)} {g : Framed k (Spread d) V},
      Blend r g (q.shift x.j) p (q'.shift y.j) p' →
      ∀ {a : Device P X (Stamp d)} {a' : Device P Y (Stamp d)},
        a.A = A → a'.A = A' →
        a.Mounts q p → a.Wired → a'.Mounts q' p' → a'.Wired →
      ∀ {c : Device P₁ (X ⊗ₒ Y) (Spread d)} {c' : Device P₂ (X ⊗ₒ Y) (Spread d)},
        c.Mounts r g → c.Wired → r.Live P₁ → (a.move x.m).LeftSplit c →
        c'.Mounts r g → c'.Wired → r.Live P₂ → (a'.move y.m).RightSplit c' →
      ∀ n (m : ℕ), 0 < m →
        ∃ i, Sweeps (c.stall r) (c'.stall r) m i ∧ Eddy n i f (blur A A' m n)

/-- Printer cartridge compatibility with polynomial. -/
def Prints (U : Scope C) (s : Scalar R) (π : Iris R)
    (T : Target C) (F : AF R.B C) : Prop :=
  (∀ A, U.sys.mass (F A) = R.capacity 0 (R.obj A)) ∧
  ∀ {d} {A A' : StampDiag d R} {D D'}, Bright s A D → Bright s A' D' →
    ∃ G f, IsBox T (tensorBi C) D D' (A.post F) (A'.post F) G ∧
      Crossings f ((π A).beta (π A')) ∧ ∀ W ∈ joint D D', f W = U.sys.mass (G W)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
