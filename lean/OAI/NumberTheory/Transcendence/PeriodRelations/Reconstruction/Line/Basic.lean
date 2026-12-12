module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys

/-!
# Comparison by one projective line

Paper 3: lem:comparison-line, including the finite-place comparison.
We also output c.

We need not assume W has nonnegative weights, only that ℚ(1)
occurs in the dual.

Expression e output by number from a finite menu.
Can use any index enumeration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Line
open Matrix Groups MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

open Deep Arith.Local

/-- Dual tensor powers (zero allowed). -/
def power : ℕ → TensorExpr
  | 0 => .one
  | i+1 => .tens (.dual .x) (power i)

/-- Nonempty sum of dual powers. -/
inductive SumPowers : TensorExpr → Prop
  | power (i : ℕ) : SumPowers (power i)
  | plus {e f} : SumPowers e → SumPowers f → SumPowers (.plus e f)

def SeesTate (W : Sys K n) : Prop :=
  ∃ f, (tateSys.base bot_le).IsHom W.dual f ∧ f ≠ 0

structure Certificate (W : Sys K n) (e : TensorExpr) (j : ℕ)
    (v : e.idx n → ℤ) (c : e.idx n → qbar) : Prop where
  shape : SumPowers e
  even : Even j
  nonzero : v ≠ 0
  nonzero_c : c ≠ 0
  stabilizer (g) : g ∈ W.mt RI.hod ↔
    let x := fun i => (v i : ℂ)
    (e.eval g).val *ᵥ x ∈ ℂ ∙ x
  hodge (M) : ((W.eval e).tateTwist (tateSys.base bot_le) (-j)).HasMHS RI.hod M →
    M.IsHodge (fun i => (v i : ℂ))
  field (i) : (c i : ℂ) ∈ W.componentField
  complex : (e.eval W.P).val *ᵥ (fun i => (v i : ℂ)) =
    (2 * Real.pi * Complex.I)^j • (fun i => (c i : ℂ))
  p_adic (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
    (e.eval (W.ppD p ι)).val *ᵥ (fun i => (v i : BD p)) =
      BD.t (tateCycloCp p ι)^j • (fun i => algebraMap _ (BD p) (ι (c i)))
  cut (q) : q ∈ zClosureOver qbar {W.P} ↔
    (e.eval q).val *ᵥ (fun i => (v i : ℂ)) ∈ ℂ ∙ (fun i => (c i : ℂ))

open Marked External

abbrev Order :=
  (e : TensorExpr) → (r : ℕ) → Fin (Fintype.card (e.idx (Fin r))) ≃ e.idx (Fin r)

def output (order : Order) (menu : ℕ → TensorExpr)
    {r : ℕ} (W : Sys K (Fin r)) (b : ℕ) : Token :=
  GIVE (m j : ℕ),
  GIVE (v : (menu m).idx (Fin r) → ℤ) (c : (menu m).idx (Fin r) → qbar) (χ : qbar),
    requiring (Certificate W (menu m) j v c ∧ primitive W.componentField χ) <|
    requiring (r ≤ b ∧ m ≤ b ∧ j ≤ b) <|
    unary r ⊞ₜ unary m ⊞ₜ unary j ⊞ₜ
    array (fun i => integer (v (order _ _ i))) ⊞ₜ
    root χ ⊞ₜ array (fun i => coord χ (c (order _ _ i)))

/-- Find expression B(W), exponent j, integral line generator v, and c in E. -/
def ComparisonLine : Prop :=
  ∀ (F : Format) (order : Order), ∃ menu b, ∃ f : Solver,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (θ : ℂ),
    primitive K θ → ∀ p : F.Input K, SeesTate p.sys →
      f.does (root θ ⊞ₜ p.token θ) (output order menu p.sys b)

end OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Line
