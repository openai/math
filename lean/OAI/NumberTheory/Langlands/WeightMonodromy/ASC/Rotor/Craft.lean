module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Playbill
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Factory
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds

/-! # Spinning a rotor on an emitter base -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

open Mixed _root_.Filter

/-- For each input on any valid emitter base (under Ambient),
there is a spindle supporting a rotor factory away from finitely
many prime places. -/
def Craft [PeriodRings] : Prop :=
  ∀ (B : Base) [B.Valid] [Ambient B.R] {ℓ : ℕ} [Fact ℓ.Prime] (X : Interp.Input ℓ),
    ∃ (s : Spindle B.R) (away : Set B.R.Place)
      (S : Static) (M : Mount S B.R) (c : Climate S),
      s.Valid B.pal Set.univ 1 ∧
      (∀ᶠ p in cofinite, B.prime p ∈ away) ∧
      M.Valid ∧ c.Valid ∧ Factory (shows s) away M c X

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
