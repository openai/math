module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-!
# Equivalent vertex labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Filter

variable {I : Type} {N : I → Ac.{0}}

/-- Vertex labels agree in width and annually eventually (word and spectator). -/
def Twins (U : UFrame I) (x y : Grain N) :=
  x.width = y.width ∧ ∀ᶠ i in U.f, x.w i = y.w i ∧ x.aux i = y.aux i

namespace Twins

variable {U : UFrame I} {x y z : Grain N}

@[refl] theorem refl (x : Grain N) : Twins U x x :=
  ⟨rfl, .of_forall fun _ => ⟨rfl,rfl⟩⟩

@[symm] theorem symm (h : Twins U x y) : Twins U y x :=
  ⟨h.1.symm, h.2.mono fun _ k => ⟨k.1.symm,k.2.symm⟩⟩

theorem trans (h : Twins U x y) (k : Twins U y z) : Twins U x z := by
  refine ⟨h.1.trans k.1, ?_⟩
  filter_upwards [h.2,k.2] with i a b using ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem equivalence (U : UFrame I) : Equivalence (Twins (N := N) U) :=
  ⟨refl, fun h => h.symm, fun h k => h.trans k⟩

theorem atom (h : Twins U x y) : ∀ᶠ i in U.f, x.atom i = y.atom i :=
  h.2.mono fun _ k => by rw [Grain.atom, Grain.atom, k.1, k.2]

end Twins

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
