module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Bill

/-!
# Padding a shot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open FundamentalCurve

open scoped Ac
open ED ArithmeticIntersections Arith Scope
variable [Division]
  {C : Ac.{0}} [Tensor C] {U S : Scope C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
  {d : ℕ} {X Y : C}

def Key.pad {B : Type} [CommRing B] [Algebra k B] (q : Key k₀ B U X) (Y : C) :
    Key k₀ B U (X ⊗ₒ Y) where
  op := ((tRight (U.i Y)).endHom (U.i X)).comp q.op
  scal a := by
    change q.op _ ▷ₐ _ = _
    rw [q.scal, tScalar_tensor_left, U.i_tensor, AF.map_aid]

def Device.pad {ι : Type} [Fintype ι] (a : Device P X ι) (Y : C) :
    Device P (X ⊗ₒ Y) ι where
  A := a.A.post (tRight (P.F Y))
  g := ⟨fun W =>
    ((tRight (P.bundle Y).gen).iso (a.g.e W)).trans
      (R.gen.iso (P.F.mul X Y))⟩

def Shoot.pad (s : Shoot k₀ P d) (Y : C) : Shoot k₀ P d where
  X := s.X ⊗ₒ Y
  B := s.B
  q := s.q.pad Y
  p := s.p
  a := s.a.pad Y

/-- Invariance of Gram plates on bright families under padding. -/
def FixedPad (k₀ : Scalars C k) (P : U.Paint R) (π : Iris R) : Prop :=
  ∀ {d} (s : Shoot k₀ P d), s.Lit →
    ∀ Y, U.sys.mass Y = 1 → π (s.pad Y).a.A = π s.a.A

variable [Forms.Points k] [Forms.Points.FramesAPI k]

def Touch (s t : Shoot k₀ P d) (x : Port P P₁) (y : Port P P₂) (c : ℝ) : Prop :=
  ∃ Y, U.sys.mass Y = 1 ∧ Charged s (t.pad Y) x y c

def Flashes (k₀ : Scalars C k) (π : Iris R) (x : Port P P₁) (y : Port P P₂) : Prop :=
  ∀ {d} (s t : Shoot k₀ P d), s.Lit → t.Lit →
    ∀ {c}, Touch s t x y c → ∀ B : ℕ, 0 < B →
      ∃ f I,
        Crossings f ((π s.a.A).beta (π t.a.A)) ∧
        (∀ n, 0 < n → Eddy n (I n) f (blur s.a.A t.a.A (span B n) n)) ∧ RunPays B I c

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
