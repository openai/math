module

public import OAI.NumberTheory.Langlands.LMS.Stage.Jump.RackJump
public import OAI.NumberTheory.Langlands.DyadicKMAPI
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Gaussian extension — bounds, admissible jumps, candidates

`Gauge`: a tail bound on all dyadic powers at square-root scale.
All centered points satisfy some bound (by dyadic KM).
This fits exactly with replication (dyadic square) and ultralimit:
in replications a bound persists, and in an ultralimit a uniform bound
ensures *tight* representation. Admissible jumps preserve bounds;
we also want them to carry joint Jensen tests.

A `Candidate` is any admissible jump out of the starting stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

structure Gauge where
  radius : ℝ
  nonneg : 0 ≤ radius
  cutoff : ℝ → ℝ
  cutoff_nonneg ε : 0 ≤ cutoff ε

instance : Inhabited Gauge := ⟨⟨0, le_rfl, fun _ => 0, fun _ => le_rfl⟩⟩

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D] {A : Row C}

/-- A bound on a point, uniform for dyadic powers. -/
structure Gauge.Fits (g : Gauge) {S : LMS C} (x : S A) : Prop where
  norm : dist x 0 ≤ g.radius
  tail (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    tail₂ (S.dyadic x k) 0 (g.cutoff ε * √(2 ^ k)) ≤ ε * √(2 ^ k)

namespace Stage

open EN

variable {V : Type} {n : V → ℝ} {S : Stage C n} {T : Stage D n}

structure Jump.Admissible (j : Jump S T) : Prop where
  preserves : j.Preserves
  fits (p : RefSite V) {A} {x : S.sys p A} (hx : (S.sys p).Centered x)
    {g : Gauge} : g.Fits x → g.Fits (j.map p x)

structure Candidate (S : Stage C n) where
  D : Ac.{0}
  [tensor : Tensor D]
  [rows : Rows D]
  T : Stage D n
  j : Jump S T
  adm : j.Admissible

attribute [instance] Candidate.tensor Candidate.rows

namespace Candidate

variable (k : Candidate S)

abbrev reg := k.j.reg
abbrev row (A : Row C) := k.reg.row A
abbrev sys (p : RefSite V) := k.T.sys p
abbrev Pt (p : RefSite V) (A : Row C) := k.sys p (k.row A)

end Candidate
end Stage
end OAI.NumberTheory.Langlands.LMS
