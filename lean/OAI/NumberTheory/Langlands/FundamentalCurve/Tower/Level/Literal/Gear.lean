module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Roll

/-!
# Gear for production
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal


variable [SecondCountableTopology T.K]

namespace Instrument

/-- Append a spectator. -/
def seat (a : Instrument n d X) (Z : L.Spool) : Instrument n d (X.tensor Z) :=
  ⟨a.C, a.frame, fun p => (X.wr Z).comp (a.act p),
    fun p => (a.atPose p).seat Z⟩

omit [SecondCountableTopology T.K] in
lemma pads_seat (a : Instrument n d X) (hz : Z.Pos) :
    a.Pads (a.seat Z) (AlgHom.id _ _) :=
  ⟨hz, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- A fresh parameter on a padded instrument. -/
structure Adds (a : Instrument n d X) (c : Instrument n d (X.tensor Z))
    (f : a.C →ₐ[B.k] c.C) (z : c.C) : Prop extends Pads a c f where
  rank : Z.h.rank = 1
  parameter : ∃ t : Mor Z.h.inB Z.h.inB, t.Diffuse ∧
    ∀ p, KEnd.hom (c.act p z) = X.gen ◁ₐ L.H.gen.map t
  fresh : Trop.FreshParam f.toRingHom z

end Instrument

/-- Instrument admission predicate. -/
structure Club (L : T.Level) (n : ℕ) where
  has {d : Type} [Fintype d] {X : L.Spool} : Instrument n d X → Prop


def Club.Ready (K : Club L n) (a : Instrument n d X) : Prop :=
  a.Good ∧ K.has a

/-- Gear for combining instruments and displaying them. -/
structure Gear (K : Club L n) : Prop where
  seat {d : Type} [Fintype d] {X Z : L.Spool} {a : Instrument n d X} :
    K.Ready a → Z.Pos → K.Ready (a.seat Z)
  blend {d e : Type} [Fintype d] [Fintype e] {X Y : L.Spool}
      {a : Instrument n d X} {b : Instrument n e Y} :
    K.Ready a → K.Ready b →
    ∃ (Z : L.Spool) (c : Instrument n (d ⊕ e) (X.tensor (Y.tensor Z))), ∃ f g,
      Z.Pos ∧ K.Ready c ∧ a.Mix (b.seat Z) c f g
  add {d : Type} [Fintype d] {X : L.Spool} {a : Instrument n d X} :
    K.Ready a →
    ∃ (Z : L.Spool) (c : Instrument n d (X.tensor Z)), ∃ f z,
      K.Ready c ∧ a.Adds c f z
  showRoll {d : Type} [Fintype d] {X : L.Spool} {a : Instrument n d X} :
    K.Ready a → ∃ w, Nonempty (Roll a w)
  enroll {d : Type} [Fintype d] {X : L.Spool} {a : Instrument n d X}
      {w : B.pool.Word} (R : Roll a w) (x y : Screen L n) :
    ∃ (Z : L.Spool) (v : B.pool.Word) (S : Roll (a.seat Z) v),
      Z.Pos ∧ (∀ c, (S.ink c).val = (R.ink c).val) ∧
        x ∈ sheet L n v ∧ y ∈ sheet L n v


/-- At pose one the solo reads the base harness itself. -/
structure Instrument.Voice {Q : B.R.NG} (a : Instrument n d (hard L Q))
    (i : Fin n) (A : Harness d (hard L Q)) : Prop extends a.Solo i A where
  reads : A.gauge.Reads a.frame (fun x => KEnd.hom (a.act 1 x))
  strictAct x : (hard L Q).h.Strict _ (KEnd.hom (a.act 1 x))

/-- Simultaneous approximation of finite lists of vectors. -/
def Audition (K : Club L n) : Prop :=
  ∀ (i : Fin n) (D : Type) [Fintype D] (v : D → L.height) (δ : ℝ), 0 < δ →
    ∃ (d : Type) (_ : Fintype d) (Q : B.R.NG)
      (a : Instrument n d (hard L Q)) (A : Harness d (hard L Q))
      (r : D → d → ℚ),
      K.Ready a ∧ a.Voice i A ∧
        ∀ j, L.rowDefect A.family (rationalRow (r j)) (v j) ≤ δ ^ 2

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
