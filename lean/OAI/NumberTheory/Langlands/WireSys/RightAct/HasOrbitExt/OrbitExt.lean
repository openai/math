module

public import OAI.NumberTheory.Langlands.WireSys.Act

/-!
# Embeddings compared on invariants
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

variable {C : Ac} [Tensor C] {S T U : WireSys C} {G : Type*} [Monoid G]

/-- Embeddings agree on invariants only if related by the action. -/
def HasOrbitExt (a : S.RightAct G) (T : WireSys C) : Prop :=
  ∀ e f : S.Emb T, a.fix Set.univ ≤ e.eqLocus f → ∃ g, f.comp (a.act g) = e

variable {a : S.RightAct G}

theorem HasOrbitExt.iff (h : a.HasOrbitExt T) (e f : S.Emb T) :
    a.fix Set.univ ≤ e.eqLocus f ↔ ∃ g, f.comp (a.act g) = e :=
  ⟨h e f, by rintro ⟨g,rfl⟩ X p hp; exact congrArg f.app (hp g trivial)⟩

theorem HasOrbitExt.of_emb (h : a.HasOrbitExt T) (i : U.Emb T) : a.HasOrbitExt U := by
  intro e f he
  obtain ⟨g,hg⟩ := h (i.comp e) (i.comp f) fun _ _ hp => congrArg i.app (he hp)
  exact ⟨g, Emb.ext fun p => i.injective (congrArg (fun b : S.Emb T => b p) hg)⟩

end OAI.NumberTheory.Langlands.WireSys.RightAct
