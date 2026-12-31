module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Criteria

/-!
# Binary operators

Definition of the class `B` of `fc:binary:selection` (`Selected`), given
a denominator predicate. We use the primal orientation. The elementary
expressions (`Expr`) are given inductively, as after that theorem; shift
and flip are *derived* operations. Selected operators are those represented
by such expressions after amplification.

For `fc:binary:division` we specify the quotient
without a default-value inverse: require the composition identity together
with zero extension. `Quotient` below. NB the multiplication convention of
the paper means the composition is the **denominator after** the quotient.

As elsewhere in this interface the profile witnessing permission to divide
need only be continuous: given the margin we can replace it by a smooth
cylindrical test between the two profiles. The outer profile `U` **of
a denominator itself** should still be smooth cylindrical in applying
the propagation argument as written. It will be part of the concrete
denominator predicate. This should not be confused with the weakened
predicate in `Game` for high-level applications.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

/-- Denominator predicate as a parameter. -/
structure Denoms (W : Wires A k) where
  Has : {X Y : W.C} → Pattern G.Z → (G.Z → G.Z → Mor X Y) → Prop

variable {W : Wires A k} {X Y T : W.C}

/-- The quotient operator, primal orientation. -/
structure Quotient (U : Pattern G.Z) (d : G.Z → G.Z → Mor Y T)
    (f : G.Z → G.Z → Mor X T) (q : G.Z → G.Z → Mor X Y) : Prop where
  seq (x y) : q x y ≫ₐ d x y = f x y
  zero (x y) : 0 < U (x / y) → q x y = 0

namespace Denoms

variable (D : W.Denoms)

/-- Elementary binary expressions. -/
inductive Expr (D : W.Denoms) : {X Y : W.C} → (G.Z → G.Z → Mor X Y) → Prop
  | left {X Y : W.C} {a : Mor X Y} (ha : W.Strict a) :
      Expr D (fun x _ => W.tr x a)
  | right {X Y : W.C} {a : Mor X Y} (ha : W.Strict a) :
      Expr D (fun _ y => W.tr y a)
  | add {X Y : W.C} {f g : G.Z → G.Z → Mor X Y}
      (hf : Expr D f) (hg : Expr D g) : Expr D (f + g)
  | seq {X Y T : W.C} {f : G.Z → G.Z → Mor X Y} {g : G.Z → G.Z → Mor Y T}
      (hf : Expr D f) (hg : Expr D g) : Expr D (fun x y => f x y ≫ₐ g x y)
  | amp {X Y : W.C} {f : G.Z → G.Z → Mor X Y} (hf : Expr D f)
      (V : W.C) (hV : 0 < W.size V) :
      Expr D (fun x y => f x y ▷ₐ V)
  | inverse {X Y : W.C} {f : G.Z → G.Z → Mor X Y} {g : G.Z → G.Z → Mor Y X}
      (hf : Expr D f) (hl : ∀ x y, f x y ≫ₐ g x y = aid _)
      (hr : ∀ x y, g x y ≫ₐ f x y = aid _) (hg : ∀ x y, W.Strict (g x y)) :
      Expr D g
  | limit {X Y : W.C} {g : G.Z → G.Z → Mor X Y} (f : ℕ → G.Z → G.Z → Mor X Y)
      (hf : ∀ n, Expr D (f n))
      (h : W.score.UnifRank (fun i => Function.uncurry (f i)) (Function.uncurry g))
      (hg : ∀ x y, W.Strict (g x y)) :
      Expr D g
  | divide {X Y T : W.C} {f : G.Z → G.Z → Mor X T} {d : G.Z → G.Z → Mor Y T}
      {U F : Pattern G.Z} {q : G.Z → G.Z → Mor X Y}
      (hf : Expr D f) (hd : Expr D d)
      (hU : D.Has U d)
      (hF : U.Envelope F)
      (ht : G.Tests W.score.nu F f)
      (hq : Quotient U d f q) :
      Expr D q

/-- The selected class: elementary expression after amplification. -/
def Selected (f : G.Z → G.Z → Mor X Y) : Prop :=
  ∃ V, 0 < W.size V ∧ D.Expr (fun x y => f x y ▷ₐ V)

end Denoms
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
