module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.FilmFilm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Price
public import OAI.NumberTheory.Langlands.FramesAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi.SquareLift

/-!
# Coupled bill of two gauges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open Analysis.Langlands

open FundamentalCurve Trop Forms _root_.CategoryTheory
open scoped Ac
open ED ArithmeticIntersections Arith Scope
variable [Division]
  {C : Ac.{0}} [Tensor C] {U S : Scope C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
  {d : ℕ} {X Y : C}

/-- A projected gauge, in unary. -/
structure Shoot (k₀ : Scalars C k) (P : U.Paint R) (d : ℕ) where
  X : C
  B : CommAlgCat.{0} k
  q : Key k₀ B U X
  p : Framed k (Stamp d) B
  a : Device P X (Stamp d)

variable (s t : Shoot k₀ P d)

structure Shoot.Lit : Prop where
  mass : U.sys.mass s.X = 1
  many : ManyUnits k s.B
  mount : s.a.Mounts s.q s.p
  live : s.q.Live P
  bright : ∃ D, Bright (ink P k₀) s.a.A D

/-- The two sites are orthogonal in that the other axis is passive. -/
def Side (k₀ : Scalars C k) (x : Port P P₁) (y : Port P P₂) : Prop :=
  ∀ {d} (s : Shoot k₀ P d), s.Lit →
    (s.q.shift x.j).Passive P₂ ∧ (s.q.shift y.j).Passive P₁

/-- Fee comparison with slot. -/
structure Mirrors {B : CommAlgCat.{0} k} (r : Key k₀ B S X)
    (P₁ : S.Paint R₁) {M : Type} [Ring M] [Algebra k M]
    (m : Meter k M) (act : B →ₐ[k] M) : Prop where
  live : r.Live P₁
  priced : m.Priced
  rat b : m.rat (act b)
  height b : m.height (act b) = ((P₁.bundle X).meter (P₁.field k₀)).height (r.alg P₁ b)

variable [Points k] [Points.FramesAPI k]

def Shoot.pt (b : Bool) (i : Fin d) : Phi s.B :=
  s.p.phi (stampRow (some (b, i)))

def total {B : CommAlgCat.{0} k} (f : s.B ⟶ B) (g : t.B ⟶ B) :
    Square ℚ (Phi B) :=
  let z b := ∑ i, 2 • Square.sq ℚ (Phi.map f (s.pt b i) + Phi.map g (t.pt b i))
  z false - z true

def Charged (x : Port P P₁) (y : Port P P₂) (c : ℝ) : Prop :=
  ∃ (B : CommAlgCat.{0} k) (f : s.B ⟶ B) (g : t.B ⟶ B)
    (r : Key k₀ B S (s.X ⊗ₒ t.X))
    (M : Type) (_ : Ring M) (_ : Algebra k M)
    (act : B →ₐ[k] M) (m m' : Meter k M) (D : Trop k B),
    ManyUnits k B ∧
    (∀ b, r.op (f b) = (s.q.shift x.j).op b ▷ₐ S.i t.X) ∧
    (∀ b, r.op (g b) = S.i s.X ◁ₐ (t.q.shift y.j).op b) ∧
    Mirrors r P₁ m act ∧ Mirrors r P₂ m' act ∧
    Phi.SquareLift (total s t f g) D ∧
    (Reading.fixed act).price m |D| + (Reading.fixed act).price m' |D| = c

def Snaps (k₀ : Scalars C k) (π : Iris R) (x : Port P P₁) (y : Port P P₂) : Prop :=
  ∀ {d} (s t : Shoot k₀ P d), s.Lit → t.Lit →
    ∀ {c}, Charged s t x y c → ∀ B : ℕ, 0 < B →
      ∃ f I,
        Crossings f ((π s.a.A).beta (π t.a.A)) ∧
        (∀ n, 0 < n → Eddy n (I n) f (blur s.a.A t.a.A (span B n) n)) ∧ RunPays B I c

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
