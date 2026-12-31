module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Roll
public import OAI.NumberTheory.Langlands.OrdersVisible

/-!
# Literal attainment on powers of the fundamental curve

See `Attained`, targeting `att:approx`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open Analysis.Langlands

@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X : L.Spool}
variable {d : Type} [Fintype d]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

def Annex.vectorI (w : Annex L) (n : ℕ) : Legs n L.height →ₗᵢ[ℝ] Legs n w.E where
  toFun x := WithLp.toLp 2 fun i => w.embed (x i)
  map_add' _ _ := by ext; exact map_add w.embed _ _
  map_smul' _ _ := by ext; exact w.embed.map_smul _ _
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp

def Annex.embedT (w : Annex L) : Tens n L.height →L[ℝ] Tens n w.E :=
  PSquare.map (w.vectorI n).toContinuousLinearMap

/-- `τ ∘ u`, in gauge coordinates at widths zero and f.width. -/
def applied (a : Instrument n d X) (r : Framed.Route d a.C) (p : Poses L n)
    (f : Script (d → ℚ)) (u : X.Endˣ) : X.End :=
  a.act p (f.jump r) * u

/-- Transverse bound for every nonnegative multiple. -/
def Low (a : Instrument n d X) (r : Framed.Route d a.C) (p : Poses L n)
    (f : Script (d → ℚ)) (u : X.Endˣ) (b : ℝ) : Prop :=
  ∀ m : ℕ,
    let g := (a.atPose p).gauge
    L.transverse.pole (g.lat 0) (g.lat (f.repeats m).width)
      (KEnd.hom (applied a r p (f.repeats m) (u ^ m))) ≤
      ENNReal.ofReal (m * b * ratio p * X.h.rank)

variable [SecondCountableTopology T.K]

abbrev ListOn (P : Permission L.ground.Z) := P.Support L.ground.Pt
abbrev Profiles (P : Permission L.ground.Z) := P.Dvs L.ground.Pt
abbrev orders (P : Permission L.ground.Z) := L.game.powerOrders false L.score true P
abbrev board (P : Permission L.ground.Z) := L.game.board false true P.ctx

variable {P : Permission L.ground.Z}

/-- On each unary marker, delete finitely many compact orbits. -/
def Standard (s : ListOn P) : Prop :=
  ∀ i, ∃ t : Finset L.ground.Pt, (∀ p ∈ t, IsCompact (MulAction.orbit L.ground.Z p)) ∧
    ((s (.unary i)).val : Set L.ground.Pt) = ⋃ p ∈ t, MulAction.orbit L.ground.Z p

def toOpen (s : ListOn P) :
    Screen L P.n →ₐ[B.k] (orders P).O s (board P) :=
  ((orders P).inc s (board P)).hom

def Passes (s : ListOn P) (N : ℝ) (h e : Profiles P) (x y : Screen L P.n) : Prop :=
  ∃ a b, (orders P).Test s (board P) N h e (a / b) ∧
    a.val = toOpen s x ∧ b.val = toOpen s y

def LowEither (a : Instrument P.n d X) (r : Framed.Route d a.C)
    {w : B.pool.Word} (R : Roll a w) (s : ListOn P)
    (f : Script (d → ℚ)) (x y : sheet L P.n w) (b : ℝ) : Prop :=
  ∀ p : Poses L P.n, Permission.Safe s p → ∃ u v : X.Endˣ,
    u.val = R.read p x ∧ v.val = R.read p y ∧
    Low a r p f (u * v⁻¹) b ∧ Low a r p f.neg (v * u⁻¹) b

/-- Approximation of att:approx, with mark data, pivots and one-word realization. -/
def Takes (s : ListOn P) (t : Tens P.n L.height) (h ρ : Profiles P) (d₀ : Dial) (ε : ℝ) : Prop :=
  ∃ (N : ℕ) (d : Type) (_ : Fintype d) (f : Script (d → ℚ))
    (w : B.pool.Word) (X : L.Spool) (a : Instrument P.n d X) (R : Roll a w)
    (A : Annex L) (α : Accent A P.n d) (z : a.C) (r r' : Framed.Route d a.C)
    (x y : sheet L P.n w),
    0 < N ∧
    Tuned A a α z ∧ d₀.rel a.frame z r ∧ d₀.rel a.frame (z+1) r' ∧
    dist ((N : ℝ)⁻¹ • f.tensor α) (A.embedT t) < ε ∧
    Passes s N h (ε • ρ) x y ∧
    LowEither a r R s f x y (N * ε)

/-- A pair has approximations with fixed deletion and envelope and error going to zero. -/
def Attained (t : Tens P.n L.height) (h : Profiles P) : Prop :=
  ∃ s ρ, Standard s ∧ 0 ≤ ρ ∧
    (orders P).Fits s h ∧ (orders P).Fits s ρ ∧
    ∀ (d₀ : Dial) (ε : ℝ), 0 < ε → Takes s t h ρ d₀ ε

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
