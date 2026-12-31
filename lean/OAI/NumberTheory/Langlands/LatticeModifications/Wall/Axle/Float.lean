module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax

/-!
# The moving (deep well) variant of Axle

Input/output syntax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open AG Space _root_.CategoryTheory Shape Scene MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}
  {F : FieldOver R.toGround} {C : Scene S F}

/-- Time-dependent draw on an arbitrary open of the time line including zero.
The static slice (`Axle.draw`) is the specialization. -/
structure Float (a : Axle D S) where
  I : Space R.k
  time : I ⟶ R.line
  start : I R.home
  draw : I ×ₛ R.meadow S.Rung ⟶ S.atlas ⊤

variable {a : Axle D S}

structure Float.Ready (b : a.Float) : Prop where
  open_time : OpenImm b.time
  start : b.time.app b.start = (0 : R.Coord _)
  specializes {A : R.Alg} (u : b.I A) (z) : b.time.app u = (0 : R.Coord _) →
    b.draw.app (u,z) = a.draw.app z

/-- Defeq `F.mixed` from TubeAPI. Avoid a public dependency. -/
abbrev mixed {G : Ground} (F : FieldOver G) (s : ℝ) (L : ℕ) : Ideal F.W :=
  Tags.integralDepth G.p F.K s ⊔ Ideal.span {(G.p : F.W)^L}

def Agrees {A : Type} [CommRing A] (J : Ideal A) (x y : S.Matrices A) : Prop :=
  Matrices.map (Ideal.Quotient.mk J) x = Matrices.map (Ideal.Quotient.mk J) y

/-- Weather condition at a single actual scene. Depth `s` can be arbitrarily large here.
We use ratio 1; `a.r` ignored. `L` is chosen after `(C,s,o)`, before the Float. -/
structure Float.Banks (b : a.Float) (s : ℝ) (L : ℕ)
    (o : C.Strings) (t : unitBall F.K) (f : Tariff D C) : Prop where
  ne : t ≠ 0
  small : ‖t‖ < 1
  smul (j : R.JAll) (x : C.Strings) (d) : f (j • x) d = f x (op j • d)
  support (x : C.Framed) (d) : f x.strings d ≠ 0 →
    ∃ j : R.JAll, a.Pinned (j⁻¹ • x) (op j • d)
  test (x y : C.Framed) (d e) :
    a.Pinned x d → a.Pinned y e → f x.strings d ≠ f y.strings e →
    ∃ δ, 0 < δ ∧ δ ≤ s ∧
      ¬C.Near (.const δ) x.strings y.strings ∧
      (C.Near (.const δ) x.strings o ∨ C.Near (.const δ) y.strings o)
  sample (d) (u : b.I F.ring) (z : R.meadow S.Rung F.ring) (hu) :
    d ∈ a.window →
    (R.meadow S.Rung).map F.red z = zero S →
    core.proj R.p F.ring (b.time.app u) = (t : F.ring) →
    ∃ x : C.Framed, x.pilot.badge = a.b ∧
      Agrees (mixed F s L) x.data (S.full (b.draw.app (u,z))) ∧
      f x.strings d = a.poly F.naturalEnv ⟨(b.time.app u,z),hu⟩

/-- Victory at a single weather and high enough nudge precision. -/
structure Floats (a : Axle D S) (t : unitBall F.K) (N : Precision S) (f : Tariff D C)
    (X : Screen D S) (T : Trait S) (h : VHeight (X.param T)) : Prop where
  verdant : h.Verdant
  nonneg : 0 ≤ h
  support (A : ValEnv R.k) (x : X.space A.R) (hx) :
    h A ⟨x,hx⟩ ≠ 0 → ptMap X.base (A.center x) ∈ a.b.shade X.level
  nudge : Layer.AtNudge t h N 0
  pays (y : C.Framed) (d) (x : X.space F.ring) (hx) : X.reading.Arrived t y.pilot d x →
    h F.naturalEnv ⟨x,hx⟩ = f y.strings d

class FloatLaw (S : Shape R) : Prop where
  turn {F : FieldOver R.toGround} {C : Scene S F} (o : C.Strings) {s : ℝ} (hs : 0 < s) :
    ∃ (L : ℕ) (M : ℝ), ∀ {D : Setting R} {a : Axle D S} {b : a.Float}, a.Good → b.Ready →
      ∀ {t} {f : Tariff D C}, b.Banks s L o t f →
      ∀ {T : Trait S} {N} {e}, C.At (T.offset N t e) →
      (∀ i (n : ℕ+), N i = some n → M < (n : ℕ) * -Real.log ‖t‖) →
      ∀ {X : Screen D S}, X.Valid → X.Exhibits a.b a.U →
      ∃ l, ∀ Z : Screen D S, X ≤ Z → Z.Valid → l ≤ Z.level →
        ∃ h, a.Floats t N f Z T h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
