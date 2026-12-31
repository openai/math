module

public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.AdeleBasic

/-!
# Global additive characters
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace AddCharacter

variable (ψ : AddCharacter (Adele K))

/-- A nontrivial continuous additive character trivial on the number field. -/
@[expose] def IsGlobal : Prop :=
  ψ ≠ 1 ∧ ∀ x : K, ψ (algebraMap K _ x) = 1

/-- Local component. -/
@[expose] def loc (v : Place K) : AddCharacter v.Comp :=
  ψ.comp (Adele.single v)

@[simp] theorem apply_single (v : Place K) (x : v.Comp) :
    ψ (Adele.single v x) = ψ.loc v x := rfl

@[simp] theorem inv_loc (v : Place K) :
    ψ⁻¹.loc v = (ψ.loc v)⁻¹ := rfl

@[simp] theorem mul_loc (φ : AddCharacter (Adele K)) (v : Place K) :
    (ψ * φ).loc v = ψ.loc v * φ.loc v := rfl

@[simp] theorem scale_loc (a : Adele K) (v : Place K) :
    (ψ.scale a).loc v = (ψ.loc v).scale (a v) := by
  refine ext (fun x => ?_)
  change ψ (a * Adele.single v x) = ψ (Adele.single v _)
  refine congrArg ψ (DFunLike.ext _ _ fun w => ?_)
  rcases eq_or_ne w v with rfl | h <;> simp [*]

variable {ψ}

theorem IsGlobal.inv (h : ψ.IsGlobal) : (ψ⁻¹).IsGlobal :=
  ⟨by simpa using h.1, by simp [h.2]⟩

theorem IsGlobal.scale (h : ψ.IsGlobal) (a : K) (ha : a ≠ 0) :
    (ψ.scale (algebraMap K _ a)).IsGlobal := by
  refine ⟨mt (scale_unit_eq_one (Idele.principal K (Units.mk0 _ ha))).mp h.1, fun x => ?_⟩
  rw [scale_apply, ← map_mul, h.2]

end AddCharacter

namespace Adele

variable (K)

/-- Standard additive character, defined by the local component requirement. -/
def stdCharacter : AddCharacter (Adele K) :=
  Classical.epsilon (fun ψ => ∀ v, ψ.loc v = Langlands.stdCharacter v.Comp)

theorem stdCharacter_loc_of_exists
    (h : ∃ ψ : AddCharacter (Adele K), ∀ v, ψ.loc v = Langlands.stdCharacter v.Comp) :
    ∀ v, (stdCharacter K).loc v = Langlands.stdCharacter v.Comp :=
  Classical.epsilon_spec h

end Adele

end OAI.NumberTheory.Langlands
