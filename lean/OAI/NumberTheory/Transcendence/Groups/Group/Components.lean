module

public import OAI.NumberTheory.Transcendence.Groups.Group.Model

/-!
# Split components, statement

In the geometric-points convention for linear algebraic groups,
a constant component group says all Zariski connected components on
complex points are defined over the ground field. This also gives
splitting of the model itself, via the coordinate algebra; we'll
corroborate the statement in this stronger sense.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped TensorProduct

variable (K : Type) [Field K] [Algebra K ℂ]
  {n : Type} [DecidableEq n] [Fintype n]
  {ι : Type}

/-- Split as a finite family of geometrically integral components. -/
structure Components (s : Set (GL n ℂ)) (c : ι → Set (GL n ℂ)) : Prop where
  finite : Finite ι
  model : modelPoints K s ℂ = s
  model_c (i : ι) : modelPoints K (c i) ℂ = c i
  subset (i : ι) : c i ⊆ s
  coordinates :
    ∃ e : modelCoords K s ≃ₐ[K] (∀ i, modelCoords K (c i)),
      ∀ (i : ι), GeneralLinearGroup.map
        (((Pi.evalAlgHom K _ i).comp e.toAlgHom).toRingHom)
        (modelCoords.gl K s) = modelCoords.gl K (c i)
  geometrically (i : ι) (E : Type) [Field E] [Algebra K E] :
    IsDomain (E ⊗[K] modelCoords K (c i))

end OAI.NumberTheory.Transcendence.Groups
