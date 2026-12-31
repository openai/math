module

public import OAI.NumberTheory.Langlands.WireTransverse

/-!
# Cuts coming from flat cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {X : C}

def FromFlat (T : WireSys C) (p : T.pred X) : Prop :=
  ∃ S : WireSys C, ∃ e : S.Emb T, ∃ q, e q = p ∧ S.Flat q

theorem Flat.fromFlat {T : WireSys C} {p : T.pred X} (h : T.Flat p) : T.FromFlat p :=
  ⟨_, Emb.id T, p, rfl, h⟩

end OAI.NumberTheory.Langlands.WireSys
