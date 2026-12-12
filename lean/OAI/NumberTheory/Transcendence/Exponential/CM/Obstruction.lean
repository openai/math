module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Theory
public import OAI.NumberTheory.Transcendence.Exponential.CM.Values

import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Groups.Affine.Units

/-!
# The giant obstruction target

What we will need from the lower-bound (motion and character obstruction)
argument. It suffices to deal with the giant CM types. `P` will be the
comparison matrix.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential

open Matrix Module MClass CMTorus Groups

def GiantObstruction : Prop :=
  ∀ (G : GiantField) (D : CMData G.K), D.HasType G.giant →
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Basis n ℚ G.K) (P : GL n ℂ),
      TorsorCharObstruction (torus b) P ∧
      ∀ x z, D.Eigenperiod x z → ∀ i, Has ((P.val *ᵥ (x ∘ b)) i) (mclass z)

/-- Separate input. -/
def CMConjugation : Prop :=
  ∀ x ∈ cmSpace, MClass.conj x = x

lemma GiantField.zConnected_torus {n : Type} [Fintype n] [DecidableEq n]
    (G : GiantField) (b : Basis n ℚ G.K) : ZConnected (torus b : Set (GL n ℂ)) := by
  let H := zIdentityComponent (torus b)
  refine zConnected_iff_le_zIdentityComponent.mpr
    (G.torus_induction b H H.one_mem (fun h hh g u => H.mul_mem hh ?_))
  have hc := (regular_cochar b (G.giant.shift g)).zConnected_monoidHom_range
    zIrreducible_univ_units.zConnected
  refine hc.le_zIdentityComponent ?_ ⟨u, rfl⟩
  rintro _ ⟨_, rfl⟩
  exact cochar_mem ..

end OAI.NumberTheory.Transcendence.Exponential
