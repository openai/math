module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Birch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallReservoir

/-!
# Shelf availability at reservoir epochs

The service is for ordnances with realizable depth. Arbitrary choices
of values of the label amount function on non-large sets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open ArithmeticGeometry.Langlands

variable {R : Roster} {S : Shape R}

structure Ordnance.Tuned (A : Ordnance S) : Prop where
  note : ∃ q : ℚ, A.depth = q * Real.log R.p
  field : Nonempty (FieldOver R.toGround)

lemma Ordnance.Active.tuned {A : Ordnance S} {F} {C : Scene S F} {t}
    (h : A.Active C t) : A.Tuned where
  field := ⟨F⟩
  note := by
    obtain ⟨q,e⟩ := F.value (x := (t : F.K)) (by exact_mod_cast h.nonzero)
    refine ⟨q,?_⟩
    rw [← h.depth]
    change -Real.log ‖(t : F.K)‖ = _
    rw [e]
    have hp : (0:ℝ) < R.p := by exact_mod_cast (Nat.Prime.pos Fact.out : 0 < R.p)
    simp [pRad,Real.log_rpow hp]
/-- Label amounts on plaque sets from the trace. -/
def Setting.Trace.Amounts {D : Setting R} (ν : D.Trace) (μ : Set D.D → ℝ) : Prop :=
  ∀ s ∈ D.plaques.large, ∀ f : LocallyConstant D.Stone ℝ,
    (f : D.Stone → ℝ) = (D.plaques.extend s).indicator (fun _ => 1) → μ s = ν f

namespace Reservoir

/-- Sale service at aperture a. -/
def Stocks (r : Reservoir) (a : Aperture S) : Prop :=
  ∀ ⦃A : Ordnance S⦄, A.Tuned →
    ∀ ⦃ν e⦄, r.accept (A := A) ν e →
      ∀ ⦃μ⦄, Setting.Trace.Amounts ν μ → ∃ p : A.Birch, p.Sells e μ a

def Stocked (r : Reservoir) : Prop :=
  ∀ {R : Roster} (S : Shape R), ∃ a : Aperture S, r.Stocks a

end Reservoir
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
