module

public import OAI.NumberTheory.Langlands.QuotientSeparation
public import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UOpsCharacter

/-! Descent to Lie quotients for the unitary dual. -/

public section

namespace OAI.NumberTheory.Langlands.UDual

open Filter

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K]

lemma exists_comp_proj (ρ : UDual K) {q : LieQuotient K}
    (h : ρ.urep.lieQuotient ≤ q) :
    ∃ σ : UDual q.G, ρ = σ.comp q.proj q.proj_surjective := by
  let x := ρ.urep.onQuotient h
  have e : ρ.val = x.cl.comp q.proj := by
    refine URep.Class.char_injective (funext fun k => ?_)
    rw [URep.Class.char_comp, URep.char_cl]
    exact congrArg Matrix.trace (ρ.urep.onQuotient_proj h k).symm
  have hx : x.cl.Simple := by
    rw [← x.cl.simple_comp_of_surjective _ q.proj_surjective, ← e]
    exact ρ.simple
  exact ⟨⟨x.cl, hx⟩, UDual.ext e⟩

lemma eventually_comp_proj (ρ : UDual K) :
    ∀ᶠ q : LieQuotient K in atTop, ∃ σ : UDual q.G, ρ = σ.comp q.proj q.proj_surjective :=
  (eventually_ge_atTop _).mono fun _ => ρ.exists_comp_proj

end OAI.NumberTheory.Langlands.UDual
