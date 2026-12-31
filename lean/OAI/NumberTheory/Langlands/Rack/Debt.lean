module

public import OAI.NumberTheory.Langlands.Rack.Mark
public import OAI.NumberTheory.Langlands.Tits.TitsDefs
public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-!
# Quantitative deletion with a heat debt

Intermediate in analytic interpolation under nonzero heat defect. We
treat the heat Busemann function as a debt variable; its subharmonicity
surplus can pay for interpolation errors. A deletion operation is allowed,
parameterized by a bound for the squared distance between values of the
deleted family. This supports a branchwise asymptotic Jensen principle.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rack

universe u v
variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}

/-- A moving point with heat debt function and deletion budget. -/
inductive Debt (J : JensenTest Ω) (S : LMS C) (g : Gens S Ω) :
    ∀ {A : Row C}, (Ω → S A) → (Ω → ℝ) → ℝ → Prop
  | mark {A} {x : Ω → S A} (hx : Mark J S g x) : Debt J S g x 0 0
  | heat {A} {x : Ω → S A} (hx : Mark J S g x) (ξ : Tits (S A)) {t : ℝ} (ht : 0 ≤ t) :
      Debt J S g (fun s ↦ ξ.ray (x s) t) (fun s ↦ t * ξ.busemann 0 (x s)) 0
  | act {A B} {x b D} (hx : Debt J S g x b D) (e : Row.Iso A B) :
      Debt J S g (fun s ↦ S.act e (x s)) b D
  | mul {A B} {x : Ω → S A} {y : Ω → S B} {b c D E}
      (hx : Debt J S g x b D) (hy : Debt J S g y c E) :
      Debt J S g (fun s ↦ S.mul (x s) (y s)) (b+c) (D+E)
  | erase {A B} {x : Ω → S A} {y : Ω → S B} {b D E}
      (h : Debt J S g (fun s ↦ S.mul (x s) (y s)) b D)
      (hr : ∀ i j, rk (y i) = rk (y j)) (hd : ∀ i j, dist (y i) (y j)^2 ≤ E) :
      Debt J S g x b (D+E)
  | change {A} {x : Ω → S A} {b c : Ω → ℝ} {D}
      (hx : Debt J S g x b D)
      (hc : HasBound c)
      (he : J.source b - b J.center = J.source c - c J.center) :
      Debt J S g x c D
  | mono {A} {x : Ω → S A} {b D E} (hx : Debt J S g x b D) (h : D ≤ E) :
      Debt J S g x b E
  | shift {A} {x : Ω → S A} {b D h} (hx : Debt J S g x b D) (hh : h ∈ J.h) :
      Debt J S g (fun s ↦ shift (x s) (h s)) b D

class DebtAPI : Prop where
  result {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v} {J : JensenTest Ω}
        {S : LMS C} [S.Pure] {g : Gens S Ω},
        Joint J S g → ∀ {A} {x : Ω → S A} {b}, Debt J S g x b D →
        HasBound x ∧ HasBound b ∧
        J.source (fun s ↦ rk (x s)) = rk (x J.center) ∧
        b J.center ≤ J.source b ∧
        ∀ z, gap z (x J.center) ≤ J.source (fun s ↦ gap z (x s)) +
          ε + K * (J.source b - b J.center)

end OAI.NumberTheory.Langlands.Rack
