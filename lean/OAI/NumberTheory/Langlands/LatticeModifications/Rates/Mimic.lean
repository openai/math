module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.CoatTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Change

/-!
# Mimicking a film for mixed pricing

A sufficient condition (`MimeLaw`) for `Mimes`: move trajectories
by chains of small warps or small changes of clock.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Nat.Primes}

inductive Mimic (ε d : ℝ) : Traj p ι → Traj p ι → ℕ → Prop where
  | see {x y g} : x.See y g d → ‖g.val - 1‖ ≤ ε → Mimic ε d x y 1
  | change {x y e} : x.Change y e → e ≤ ε → Mimic ε d x y 1
  | refl (x) : Mimic ε d x x 0
  | symm {x y n} : Mimic ε d x y n → Mimic ε d y x n
  | chain {x y z n m} : Mimic ε d x y n → Mimic ε d y z m →
      StepOn y.M (Digit.slit p) → Mimic ε d x z (n+m)
  | mono {x y n m} : Mimic ε d x y n → n ≤ m → Mimic ε d x y m

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
  {K : LabelKit} {A : RateAtlas K} {G : EN.Geo K}
  {t : Tuner} {s : ℝ}

def Setup.MimeLaw (q : Setup A t h s) (Q : Choir A G p) : Prop :=
  ∀ {u}, 0 ≤ u → ∀ {x y : q.R.Film h p}, Reel.Reasonable x (body s) →
    Reel.Reasonable y (body s) → ∀ {i},
    (∀ j : q.g.Part i, Mimic (Ink.resolution s (q.level j) / pot s 0.004)
      (depth s u) (x j) (y j) 1000) →
    Mimes q.m s u (q.echo Q x i) (q.echo Q y i)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
