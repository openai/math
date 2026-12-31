module

public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor

public section

namespace OAI.NumberTheory.Langlands.RawPP.Length

variable {C : Ac} {S T : RawPP C} {G : Type} [AddCommGroup G]

/-- Descend a length along a surjective homomorphism. -/
theorem exists_descend (L : S.Length G) (f : S.Hom T) (hf : f.Surjective)
    (h : ∀ ⦃X⦄ ⦃p q : S.pred X⦄, f p = f q → L p = L q) :
    ∃ M : T.Length G, ∀ ⦃X⦄ (p : S.pred X), M (f p) = L p := by
  let m : ∀ {X}, T.pred X → G := fun p => L (hf p).choose
  have e {X} (p : S.pred X) : m (f p) = L p := h (hf _).choose_spec
  refine ⟨⟨m, ?_, ?_⟩, fun _ p => e p⟩
  · intro X
    rw [← f.app_bot, e, L.bot]
  · intro X Y a p
    obtain ⟨q,rfl⟩ := hf p
    rw [← f.app_bot, ← f.app_pre, ← f.app_inf, ← f.app_map, e, e, e, ← L.add]

/-- Check monotonicity after precomposition. -/
theorem mono_of_surjective [LE G] {L : T.Length G}
    (f : S.Hom T) (hf : f.Surjective)
    (h : ∀ ⦃X⦄ ⦃p q : S.pred X⦄, p ≤ q → L (f p) ≤ L (f q)) : L.Mono := by
  intro X p q hpq
  obtain ⟨p,rfl⟩ := hf p
  obtain ⟨q,rfl⟩ := hf q
  rw [← inf_eq_left.mpr hpq, ← f.app_inf]
  exact h inf_le_right

end OAI.NumberTheory.Langlands.RawPP.Length
