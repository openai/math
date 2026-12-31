module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flex
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

/-! # Using a model at classical parameters -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
  {F : FieldOver R.toGround}

namespace Scene

/-- Scene with standard tags at specified inputs. -/
def At (C : Scene S F) (q : S.Panel → unitBall F.K) : Prop :=
  ∀ i, (C.tag i).α = R.p - WittVector.teichmuller R.p (q i)

lemma at_standard (q : S.Panel → unitBall F.K) (hq) :
    (standard S F q hq).At q := fun _ => rfl

end Scene

namespace Model

/-- Model applies at a classical parameter. -/
structure Active (M : Model O T) (C : Scene S F) (t : unitBall F.K) : Prop where
  nonzero : t ≠ 0
  small : ‖t‖ < 1
  compatible : ∃ N e, M.Flex N ∧ C.At (T.offset N t e)

lemma active_exact (M : Model O T) {C : Scene S F} {t : unitBall F.K}
    (h : t ≠ 0) (ht : ‖t‖ < 1) (hc : C.At (T.eval t)) : M.Active C t := by
  refine ⟨h, ht, .exactOnly S, 0, M.flex_exact, ?_⟩
  convert hc
  ext; simp [Trait.offset]

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
