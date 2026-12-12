module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Pre
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod

/-!
# Targets for actual measurement

This is a candidate data format. Include finitely many weak
premeasurement setups, each representing a system X in a Betti
basis, obtained by the flag from a cell at the anchor. Specify the
system V as a subobject of the sum. For every such certificate we
will give actual measurement, including for subobjects; thus our
auxiliary condition here will suffice for the measurement theorem.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Betti Deep Groups Matrix

def Setup.Strong (S : Setup) : Prop :=
  ∃ _ : StiffGeometry, S.Weak ⟨2, Nat.prime_two⟩

def Setup.Represents (S : Setup) (pp : PP) (X : Sys ⊥ S.T) : Prop :=
  ∃ r : (S.atPt S.a).Frames (algebraMap ℚ ℂ) S.r S.indices,
    r.b = S.b ∧
    ∃ Y : Sys ⊥ (S.F ⊕ S.T),
      (r.sys pp ⊥).IsHom Y (matSnd _ _ _) ∧
      X.dual.IsHom Y (matInr _ _ _)

variable (pp : PP) {n : Type} [DecidableEq n] [Fintype n] (V : Sys ⊥ n)

/-- Specified indices and embeddings. -/
def MeasurementData {k : ℕ} (S : Fin k → Setup)
    (X : ∀ i, Sys ⊥ (S i).T)
    (b : Matrix (Σ i, (S i).T) n ℚ) : Prop :=
  (∀ i, (S i).Strong) ∧ (∀ i, (S i).Represents pp (X i)) ∧
  V.IsHom (RSys.iSum X) (b.map (algebraMap ℚ ℂ)) ∧
  Function.Injective (b.map (algebraMap ℚ ℂ)).mulVec

/-- Our target can be specified this way. -/
def MeasurementTarget : Prop :=
  ∃ k : ℕ, ∃ S : Fin k → Setup, ∃ X b, MeasurementData pp V S X b

end OAI.NumberTheory.Transcendence.MumfordTate.M
