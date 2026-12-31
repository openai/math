module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input
public import OAI.ArithmeticGeometry.Langlands.Pack.Padic
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Arithmetic interpolation interface

`Interpolate` aims at the conclusion needed from G:split of Paper 7;
see `Pack.FieldTrace` for the exact output, including fixed denominator
outside an exponentially light exceptional set per unit interval.
The route is a change of method: use tile/packing arithmetic as for
Paper 8, combined with an arithmetic signalling obstruction.

Interfaces `Travel`, `Spill`, `Tight`, `Shallow` express the required
geometric obstructions. The scalar arithmetic input is abstracted as
`Pack.SpillArithmetic`.

As elsewhere, results involving geometric representations are formulated
relative to the period rings context. These interfaces are **goals**,
to be established at the actual periods or under suitable hypotheses.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open ArithmeticGeometry.Langlands Extensions

variable [PeriodRings]

/-- Trace interpolation goal. -/
def Interpolate : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Input ℓ), Pack.FieldTrace X.s

/-- Transfer of tile expansion estimates. -/
def Travel : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Input ℓ), Pack.Transfer X.s

/-- No spill. -/
def Spill : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Input ℓ), Pack.NoSpill (pfrac ℓ) X.s

/-- No bounded depth/size deep sweep. -/
def Tight : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Input ℓ), Pack.NoTight (pfrac ℓ) X.s

/-- No shallow sweep. -/
def Shallow : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Input ℓ), Pack.NoShallow (pfrac ℓ) X.s

omit [PeriodRings] in
private theorem enumerate_powerSum {L : Type} [Field L] (s : Multiset L) :
    ∃ (d : ℕ) (α : Fin d → L), ∀ j : ℕ, s.powerSum j = ∑ i, (α i) ^ j := by
  unfold Multiset.powerSum
  induction s using Multiset.induction with
  | empty =>
    exact ⟨0, 0, fun _ ↦ by simp⟩
  | cons x s ih =>
    obtain ⟨d, α, h⟩ := ih
    refine ⟨d+1, Fin.cons x α, fun j ↦ ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, h, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma Input.map_s (X : Input ℓ) {p} (hp : p ∈ X.good) (j : ℕ) :
    algebraMap ℚ_[ℓ] (QpBar ℓ) (X.s p j) = X.ρ.barRep.char (fr p ^ j) := by
  rw [Input.s, X.a_of_mem hp, ZpMatRep.barRep, FRep.char_ofMatrix, ZpMatRep.bar_apply]
  simp [Matrix.trace]

lemma Input.powerSum (X : Input ℓ) : Pack.PowerSum X.s := by
  intro p
  refine ⟨QpBar ℓ, inferInstance, algebraMap .., ?_⟩
  by_cases hp : p ∈ X.good
  · obtain ⟨d, α, h⟩ := enumerate_powerSum (X.ρ.barRep.roots (fr p))
    refine ⟨d, α, 1, fun j _ ↦ ?_⟩
    rw [X.map_s hp, Rat.cast_one, one_mul, ← h, FRep.powerSum_roots]
  · exact ⟨0, 0, 0, fun j _ ↦ by simp [X.s_of_notMem hp]⟩

/-- Assembly assuming arithmetic and obstruction inputs. -/
theorem interpolate_of (arith : Pack.SpillArithmetic)
    (travel : Travel) (spill : Spill) (tight : Tight) (shallow : Shallow) :
    Interpolate := by
  intro ℓ _ X
  refine arith ℓ X.s X.powerSum 0 ?_ (spill ℓ X) (tight ℓ X) (shallow ℓ X)
  have h : Pack.twisted 0 X.s = X.s := by
    funext p j
    simp [Pack.twisted]
  exact h.symm ▸ travel ℓ X

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
