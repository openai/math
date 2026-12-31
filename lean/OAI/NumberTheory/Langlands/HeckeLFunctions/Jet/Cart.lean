module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Focus
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Seed
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue

/-!
# Focusing in a unary slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Pairing Forms Filter

variable [Division]
  {C : Ac.{0}} [Tensor C] {S T O : Scope C}
  {k : Type} [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
  {R : Arith} {P : O.Paint R} {d n : ℕ} {U : Studio T k}

section

variable {k₀ : Scalars C k}

/-- Set a unary action in one fresh slot. -/
structure Cart (U : Studio T k) (s : Shoot k₀ P d) where
  pos : 0 < U.W.size (T.i s.X)
  row : U.pool.I
  tag : U.pool.wire row = ⟨T.i s.X, pos⟩
  alg : s.B →ₐ[k] U.K.R

variable {s : Shoot k₀ P d} (r : Cart U s)

abbrev Cart.word := U.pool.single _ _ r.tag

structure Cart.Runs (e : O.Shift T) (m : Metering U.K)
    (z : Bool → Fin d → U.K.H) (δ : ℝ) : Prop where
  rat b : U.s.rat (r.alg b)
  put b : U.F.put r.word (e.arr (s.q.op b)) = r.alg b
  remainder i j : m.remainder r.alg (s.pt i j) (z i j) ≤ δ

end

/-- Criterion on the unary studio. -/
def Spins (e : O.Shift T) (k₀ : Scalars C k) (P : O.Paint R) (π : Iris R)
    (U : Studio T k) (m : Metering U.K) : Prop :=
  ∀ {d B : ℕ} (z : Stamp d → U.K.H), 0 < B →
    8 * ∑ i, ‖z i‖ ^ 2 < 16 * (B : ℝ)^2 →
    ∃ s : ℕ → Shoot k₀ P d, Focus π U.K.H.quat s z B ∧
      ∀ {δ}, 0 < δ → ∀ᶠ i in atTop, ∀ w : Finset U.pool.I,
        ∃ r : Cart U (s i), r.Runs e m (fun b j => z (some (b,j))) δ ∧ r.row ∉ w

/-- Criterion on the mixed venue. -/
structure Axle (V : U.Venue S n) (P : O.Paint R) (e : O.Shift T) (i : Fin n) where
  R : Arith
  A : S.Paint R
  x : Port P A
  gray : A.Gray
  cost : A.Match (V.r.beam i)
  single {X} (f : O.A X X) :
    U.W.rat (e.arr f) → V.Single i (x.j.arr f) (e.arr f)

def Turns (V : U.Venue S n) (P : O.Paint R) (e : O.Shift T) (π : Iris R) : Prop :=
  ∀ i j, i ≠ j → ∃ (a : Axle V P e i) (b : Axle V P e j), Flashes V.k₀ π a.x b.x

variable {V : U.Venue S n} {s : Shoot V.k₀ P d} {i : Fin n}
  {e : O.Shift T} {v : V.Valid}

abbrev Cart.seed (r : Cart U s) (h : Axle V P e i) (a : v.hall.Action) : a.axes.Seed d where
  R := s.B
  ρ := r.alg
  pt := s.pt
  w := v.hall.relabel r.word
  op b := h.x.j.arr (s.q.op b)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
