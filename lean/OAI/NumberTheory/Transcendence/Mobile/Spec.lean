module

public import OAI.NumberTheory.Transcendence.Mobile.Basic
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs

/-! # The mobile sensor: statement -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open Arith
open MatrixApprox

variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}

/-! ### Admissible data -/

/-- Use local height bounds on actual specializations over the complete fields. -/
def Charge (H : ℝ) (Bound : Emb qbar → ℝ → Prop) : Prop :=
  ∃ h : Emb qbar → ℝ, Emb.light h ∧ (∀ v, 0 ≤ h v) ∧ Emb.mean qbar h ≤ H ∧
    ∀ v, Bound v (h v)

structure World.Valid [Fintype J] (w : World B c J) : Prop where
  P_bound : ∀ v, GLBound c.s (w.P v)
  reader : ∀ x : B → ℂ, ((w.P true).val *ᵥ x) w.r = x w.r
  H_ge : c.goodPrec ≤ w.H
  height : Charge w.H fun v h =>
    ∀ u, UnitBound u → ∀ p a, MatSmall h (w.atPlace v.cHom u p a)

def Samples.Valid (z : Samples B c) : Prop :=
  Charge c.ℓ fun v h =>
    ∀ u, UnitBound u → ∀ s i, ‖z.atPlace v.cHom u s i‖ ≤ exp h

/-! ### The collapse game -/

variable [Fintype J] [DecidableEq J]

/-- Strategy tree of depth `d`, including one final terminal test at
each leaf. At each step the player chooses a positive-mass set of embeddings
and continues at all of them (independently). -/
def Collapse (w : World B c J) (z : Samples B c) : ℕ → Prop
  | 0 => w.Valid ∧ z.Valid ∧ w.Localizes ∧ Often c.mass fun σ =>
      ∃ g, w.Remarks σ g ∧ Terminal z (w.P false) σ g
  | d+1 => w.Valid ∧ z.Valid ∧ (
      (w.Localizes ∧ Often c.mass (fun σ =>
        ∃ g z', w.Remarks σ g ∧ Tiny z z' (w.P false) w.H σ g ∧ Collapse w z' d))
      ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (σ : qbar →+* ℂ_[p]), Often c.mass fun a =>
        ∃ w' z', Bridge w w' z z' (σ.comp a.toRingEquiv.toRingHom) ∧ Collapse w' z' d)

/-- The mobile sensor obstruction. -/
def MobilePrinciple : Prop :=
  ∃ S : ℕ,
    ∀ (B : Type) [Fintype B] [DecidableEq B] (c : Config), S ≤ c.s → c.Valid B →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      (Fintype.card J : ℝ) ≤ exp c.ℓ →
    ∀ (w : World B c J) (z : Samples B c), w.Good → z.Good (w.P false) →
    ∀ d : ℕ, (d : ℝ) ≤ c.maxDepth → ¬ Collapse w z d

/-! ### Amplified good behavior (for quantitation)

A variant less demanding on good precision versus grid separation.
The labels themselves must be very small, and the moves must permit a
second, finer localization (with larger frames) at the good parameters.
-/

/-- Same as the move simulation in `Good`, at specified parameters. -/
def World.GoodAt (w : World B c J) (u : w.Param → ℂ) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))

/-- The approximation in `Localizes`, at specified parameters and budgets. -/
def World.LocalAt (w : World B c J) (u : w.Param → ℂ) (frame precision : ℝ) : Prop :=
  ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound frame (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-precision) (w.atPlace refHom u v a)
        (w.fromFrames v F U)

def World.GoodAmp (w : World B c J) (F U : ℝ) : Prop :=
  ∃ u : w.Param → ℂ, w.GoodAt u ∧
    (∀ v a, MatSmall U (w.atPlace refHom u v a)) ∧
    w.LocalAt u F ((c.k:ℝ)^100 * U)

def Samples.GoodAmp (z : Samples B c) (P : GL B ℂ) (F U : ℝ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : GL B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp (-100 * F)) ∧
    GLBound c.ℓ M ∧
    (∀ s i, (M.val *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-U) ≤ ‖grid i j - grid i j'‖)

structure Config.ValidAmp (c : Config) (F U : ℝ) : Prop where
  frame : (c.s:ℝ)^250 ≤ F
  level : exp (100 * F) ≤ c.n
  ample : c.goodPrec ≤ U

/-- The amplified mobile sensor obstruction. -/
def AmpPrinciple : Prop :=
  ∃ S : ℕ,
    ∀ (B : Type) [Fintype B] [DecidableEq B] (c : Config), S ≤ c.s → c.Valid B →
    ∀ F U, c.ValidAmp F U →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      (Fintype.card J : ℝ) ≤ exp c.ℓ →
    ∀ (w : World B c J) (z : Samples B c), w.GoodAmp F U → z.GoodAmp (w.P false) F U →
    ∀ d : ℕ, (d : ℝ) ≤ c.maxDepth → ¬ Collapse w z d

end OAI.NumberTheory.Transcendence.Mobile
